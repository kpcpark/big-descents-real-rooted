"""Standalone self-contained exact 0-error verification engine for BigDescents.

Uses only the Python 3.10+ standard library (zero external runtime dependencies; 100% exact
integer / Fraction / polynomial arithmetic in all mathematical checks; zero floating-point
assertions; `max_abs_error == "0"`).

Primary source:
- Sergi Elizalde, Johnny Rivera Jr., Yan Zhuang ([ERZ26]),
  "Counting Pattern-Avoiding Permutations by Big Descents",
  Annals of Combinatorics (2026), DOI 10.1007/s00026-026-00805-1,
  arXiv:2408.15111v2 ([math.CO], 30 Aug 2024, 36 pp.; Section 1, Theorem 1.1, Table 1,
  Theorem 2.1, Lemma 2.2, Theorem 2.13, Theorems 3.1, 3.3, 3.5, 3.8, 3.10,
  Propositions 3.12-3.15, Section 4.2 Conjecture 4.4, Theorem 4.5).
- Per Alexandersson, "Real-rooted polynomials: open problems" (2026-12-04) and
  "Interlacing polynomials" (Wagner [Wag92] strict interlacing convention).

Independently checks all 9 exact mathematical verification suites plus a static Lean 4.36.0
repository audit (15 acyclic modules + thin barrel, proof-free `BigDescentStatement.lean`
purity, fail-closed `scripts/check_axioms.lean` covering 89 principal theorems, and
pinned Mathlib4 manifest `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
"""

from __future__ import annotations

from fractions import Fraction
import itertools
import json
import math
from pathlib import Path
import re
import time
from typing import Any

REPO_ROOT: Path = Path(__file__).resolve().parent.parent
STATEMENT_REL: str = "BigDescents/BigDescentStatement.lean"
MASTER_REL: str = "BigDescents/Master.lean"
BARREL_REL: str = "BigDescents.lean"
LAKE_MANIFEST_REL: str = "lake-manifest.json"
CHECK_AXIOMS_REL: str = "scripts/check_axioms.lean"
EXPECTED_MATHLIB_REV: str = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
EXPECTED_AUDITED_AXIOMS_COUNT: int = 89

ALLOWED_STANDARD_AXIOMS: frozenset[str] = frozenset({"Classical.choice", "Quot.sound", "propext"})
FORBIDDEN_LEAN_KEYWORDS: tuple[str, ...] = ("sorry", "axiom", "native_decide", "unsafe", "implemented_by")
STATEMENT_FORBIDDEN_TOKENS: tuple[str, ...] = (
    "theorem",
    "lemma",
    "example",
    "by",
    "sorry",
    "admit",
    "axiom",
    "native_decide",
    "unsafe",
    "implemented_by",
)

LEAN_MODULE_SPECS: dict[str, dict[str, Any]] = {
    STATEMENT_REL: {
        "lines": 288,
        "bare_src_thms": 0,
        "attr_src_thms": 0,
        "kernel_theorems": 0,
        "kernel_declarations": 37,
        "is_statement_module": True,
        "expected_local_imports": (),
        "required_symbols": (
            "bdes", "ContainsPat", "AvoidsPat", "AvoidsSet", "avoidingPerms",
            "bigDescentPoly", "revComp", "pat123", "pat132", "pat213",
            "pat231", "pat312", "pat321", "deg132", "B123Formula",
            "B213_231Formula", "IsRealRooted", "HasSimpleNegativeRoots",
            "StrictInterlaces", "RevCompInvarianceStatement",
            "MainTheorem1AStatement", "MainTheorem1BStatement",
            "MainTheorem2Statement", "MainTheorem3Statement",
            "NonVacuityStatement", "BigDescentsMasterStatement",
        ),
    },
    "BigDescents/BigDescentCombinatorics.lean": {
        "lines": 2_007,
        "bare_src_thms": 86,
        "attr_src_thms": 86,
        "kernel_theorems": 87,
        "kernel_declarations": 490,
        "expected_local_imports": ("BigDescents.BigDescentStatement",),
        "required_symbols": (
            "revCompInvariance_proved", "hasSimpleNegativeRoots_implies_isRealRooted",
            "strictInterlaces_and_simpleNeg_of_root_signs", "B132", "Bbar132",
            "glue132", "B132_succ_succ", "dp132Table", "dp132Table_spec",
            "B132_eval_zero", "B132_coeff_one", "B132_natDegree",
            "B132_leadingCoeff_pos", "Delta_sub_Plin_sq", "B132GF_quadratic",
        ),
    },
    "BigDescents/BigDescentFerrari.lean": {
        "lines": 1_730,
        "bare_src_thms": 107,
        "attr_src_thms": 107,
        "kernel_theorems": 113,
        "kernel_declarations": 316,
        "expected_local_imports": ("BigDescents.BigDescentStatement",),
        "required_symbols": (
            "ftau", "fc", "fsu", "fu", "fs", "fdr", "fdc", "fzc", "fr1", "fr2",
            "fR", "fth", "fg", "fpsi", "Delta_eq_prod_inv", "fth_strictMono",
            "fg_zc_sq", "dr_free_factor_norm_sq", "fg_zc_norm_sq", "ZIv",
            "FerrariZBox", "ferrariZBox_sound", "checkZRange_sound",
        ),
    },
    "BigDescents/BigDescentPhase.lean": {
        "lines": 1_289,
        "bare_src_thms": 23,
        "attr_src_thms": 23,
        "kernel_theorems": 23,
        "kernel_declarations": 54,
        "expected_local_imports": ("BigDescents.BigDescentFerrari",),
        "required_symbols": (
            "case1DiscCheckZ", "case1_boxes_neg", "case1_boxes_pos",
            "alphaRay", "u0Ray", "arg_fg_ray_mem", "fpsi_mem_Ioo",
            "fpsi_gt_neg_two_pi_div_three",
        ),
    },
    "BigDescents/BigDescentBranches.lean": {
        "lines": 1_014,
        "bare_src_thms": 49,
        "attr_src_thms": 49,
        "kernel_theorems": 49,
        "kernel_declarations": 99,
        "expected_local_imports": ("BigDescents.BigDescentCombinatorics", "BigDescents.BigDescentPhase"),
        "required_symbols": (
            "wallisW", "alphaCoeff", "Jbeta", "integral_Ioi_beta_eq_wallisW",
            "sqrtUpper", "sqrtLower", "SD1", "SD2", "SD3", "SD4", "Brect",
            "exists_Brect_eq_B132GF", "inner_circle_integral",
        ),
    },
    "BigDescents/BigDescentCauchy.lean": {
        "lines": 1_891,
        "bare_src_thms": 44,
        "attr_src_thms": 44,
        "kernel_theorems": 44,
        "kernel_declarations": 99,
        "expected_local_imports": ("BigDescents.BigDescentBranches",),
        "required_symbols": (
            "continuousAt_Brect_at_inv_s", "rect1_cauchy", "rect2_cauchy",
            "rect3_cauchy", "rect4_cauchy", "Icpx", "Ireal", "Mmain",
            "Brect_real_cut_jump", "Brect_cpx_cut_jump",
            "B132_eval_neg_eq_two_cut", "Icpx_sub_Mmain",
        ),
    },
    "BigDescents/BigDescentEnvelopes.lean": {
        "lines": 2_016,
        "bare_src_thms": 58,
        "attr_src_thms": 58,
        "kernel_theorems": 58,
        "kernel_declarations": 199,
        "expected_local_imports": ("BigDescents.BigDescentCombinatorics", "BigDescents.BigDescentPhase"),
        "required_symbols": (
            "fkap", "fT0", "fA", "fQ", "fKA", "fKB", "fM0", "fkap_wedge",
            "Delta_taylor_eval", "regimeR_tail_bounds", "regimeL_tail_bounds",
        ),
    },
    "BigDescents/BigDescentBoxes.lean": {
        "lines": 1_957,
        "bare_src_thms": 49,
        "attr_src_thms": 49,
        "kernel_theorems": 56,
        "kernel_declarations": 235,
        "expected_local_imports": ("BigDescents.BigDescentEnvelopes",),
        "required_symbols": (
            "NegBoxCtx", "negBoxCheckZ_sound", "PosBoxCtx", "posBoxCheckZ_sound",
            "ptTrigCheckZ_sound", "cert_M2", "cert_M1", "cert_ML", "cert_L1a",
            "cert_L1b", "cert_L2a", "cert_L2b", "cert_M3a", "cert_M3b",
            "cert_M4a", "cert_M4b", "cert_Ra", "cert_Rb", "regimeL_bounds",
            "regimeML_bounds", "boxM1_bounds", "boxM2_bounds", "boxM3_bounds",
            "boxM4_bounds", "regimeR_bounds",
        ),
    },
    "BigDescents/BigDescentBounds.lean": {
        "lines": 2_251,
        "bare_src_thms": 64,
        "attr_src_thms": 64,
        "kernel_theorems": 64,
        "kernel_declarations": 253,
        "expected_local_imports": ("BigDescents.BigDescentCauchy", "BigDescents.BigDescentBoxes"),
        "required_symbols": (
            "sqrt_sub_one_bound", "Icpx_rem_bound", "Ireal_bound_neg",
            "Ireal_bound_pos", "B132_sub_Mmain_bound", "eB", "eB_le_antitone_L",
            "eB_le_cbox", "fPhi", "fenceHi", "fenceLo",
            "B132_roots_phase_trap_of_ge_60", "B132_hasSimpleNegativeRoots_of_ge_60",
        ),
    },
    "BigDescents/BigDescent231_321.lean": {
        "lines": 1_794,
        "bare_src_thms": 40,
        "attr_src_thms": 40,
        "kernel_theorems": 40,
        "kernel_declarations": 349,
        "expected_local_imports": ("BigDescents.BigDescentCombinatorics",),
        "required_symbols": (
            "B231", "B312", "decomp_312_321", "B231_rec_3", "B231_deg_lc_eval0",
            "r0_231", "t231", "s231_gt_32_div_27", "B231_eval_t231",
            "eB_sq_add_eD_sq_lt_one", "B231_roots_and_interlacing",
            "mainTheorem2_proved",
        ),
    },
    "BigDescents/BigDescentInterlacing.lean": {
        "lines": 2_017,
        "bare_src_thms": 40,
        "attr_src_thms": 40,
        "kernel_theorems": 40,
        "kernel_declarations": 235,
        "expected_local_imports": ("BigDescents.BigDescentBounds", "BigDescents.BigDescent231_321"),
        "required_symbols": (
            "Dop", "Dmain", "Dcpx", "Dreal", "eD", "KD_norm_le",
            "Dcpx_rem_bound", "Dreal_bound_neg", "Dreal_bound_pos",
            "B132_root_u_ge_vieta", "B132_root_fPhi_pos_of_ge_60",
            "c_cancel_L_bound", "eD_le_antitone_L", "eD_le_cbox_neg",
            "eD_le_cbox_pos", "eB_sq_add_eD_sq_lt_one_cboxes",
            "eB_sq_add_eD_sq_lt_one_regimeR", "eB_sq_add_eD_sq_lt_one_ML_Lb",
            "eB_sq_add_eD_sq_lt_one_La", "B132_strictInterlaces_of_ge_60",
        ),
    },
    "BigDescents/BigDescentFiniteCerts.lean": {
        "lines": 803,
        "bare_src_thms": 13,
        "attr_src_thms": 13,
        "kernel_theorems": 13,
        "kernel_declarations": 154,
        "expected_local_imports": ("BigDescents.BigDescentCombinatorics",),
        "required_symbols": (
            "natHomEval", "natSignOk", "checkPairCert_sound", "checkBatchTbl_sound",
            "B132_base_0_1_2", "batch1_pts", "batch2_pts", "batch3_pts",
            "batch4_pts", "batch5_pts", "all_pts_3_59", "cert_all_3_59",
            "B132_finite_certs_3_59", "B132_hasSimpleNegativeRoots_of_le_59",
            "B132_strictInterlaces_of_le_59",
        ),
    },
    "BigDescents/BigDescentCompanions.lean": {
        "lines": 1_409,
        "bare_src_thms": 45,
        "attr_src_thms": 45,
        "kernel_theorems": 45,
        "kernel_declarations": 411,
        "expected_local_imports": ("BigDescents.BigDescentCombinatorics",),
        "required_symbols": (
            "B213", "decomp_213_231", "B213_eq_formula", "B213_exact_roots",
            "B213Formula_hasSimpleNegativeRoots", "B213Formula_strictInterlaces",
            "B123Formula_rec", "B123Formula_simple_and_interlacing",
            "B123Formula_hasSimpleNegativeRoots", "B123Formula_strictInterlaces",
        ),
    },
    "BigDescents/BigDescentTrivialB7.lean": {
        "lines": 1_075,
        "bare_src_thms": 38,
        "attr_src_thms": 38,
        "kernel_theorems": 38,
        "kernel_declarations": 241,
        "expected_local_imports": ("BigDescents.BigDescentCompanions",),
        "required_symbols": (
            "hasSimpleNegativeRoots_of_bdes_le_one", "B231_312_hasSimpleNegativeRoots",
            "B123_231_hasSimpleNegativeRoots", "B132_321_hasSimpleNegativeRoots",
            "B123_321_eq_zero_of_ge_five", "B123_321_four",
            "B123_321_isRealRooted_of_le_four", "gen123_132L",
            "B123_132_seven", "B123_132_seven_not_isRealRooted", "mainTheorem3_proved",
        ),
    },
    MASTER_REL: {
        "lines": 113,
        "bare_src_thms": 7,
        "attr_src_thms": 7,
        "kernel_theorems": 7,
        "kernel_declarations": 11,
        "expected_local_imports": (
            "BigDescents.BigDescentInterlacing",
            "BigDescents.BigDescentFiniteCerts",
            "BigDescents.BigDescentTrivialB7",
        ),
        "required_symbols": (
            "revCompInvariance_master", "mainTheorem1A_proved",
            "mainTheorem1B_proved", "mainTheorem2_master",
            "mainTheorem3_master", "nonVacuity_proved", "bigDescentsMaster_proved",
        ),
    },
}

PRIMARY_SOURCE_SCOPE: dict[str, Any] = {
    "primary_paper": (
        "Elizalde-Rivera-Zhuang [ERZ26], Annals of Combinatorics (2026), "
        "DOI:10.1007/s00026-026-00805-1, arXiv:2408.15111v2 ([math.CO], 30 Aug 2024, 36 pp.)"
    ),
    "title": "Counting Pattern-Avoiding Permutations by Big Descents",
    "authors": "Sergi Elizalde, Johnny Rivera Jr., Yan Zhuang",
    "catalog_anchor": (
        "Per Alexandersson, Real-rooted polynomials: open problems (2026-12-04, {132} OPEN) "
        "& Interlacing polynomials (Wagner [Wag92] strict interlacing convention)"
    ),
    "attributed_prior_art_and_companions": [
        "[ERZ26] Theorem 4.5: real-rootedness of single-pattern class [{231}] = {231, 312} (prior art, NOT claimed as novel and NOT re-formalized here).",
        "Per Alexandersson (Oct 2026, PerAlexandersson/RealRooted/theorems/big-descents-321/): real-rootedness of single-pattern class [{321}] = {321} (prior art, NOT claimed as novel and NOT re-formalized here).",
        "[ERZ26] Section 1 (revComp bdes-invariance), Lemma 2.2 / Theorem 2.1 ({132} decomposition & GF), Theorem 2.13 ({123} explicit formula attributing Bala OEIS A108838), Theorem 3.1 ({213, 231} odd-binomial formula), Theorem 3.5 ({123, 132} B_7 non-real-rootedness), Theorem 3.10 ({231, 321} recurrence), and Propositions 3.12-3.15 (trivial 2-pattern classes): formalized from first principles and explicitly attributed.",
        "Classical foundations: Erdos-Szekeres (1935) for |S_n(123, 321)| = 0 (n >= 5), Ferrari quartic factorization, Cauchy-Goursat contour integration, Wallis/Beta moment identities, Bernstein polynomial positivity, and Favard 3-term orthogonal-polynomial interlacing for Jacobi polynomials.",
    ],
    "published_external_bridges": [
        "[ERZ26] Theorem 2.13: identifies bigDescentPoly n {pat123} = B123Formula n (formula-level simple negative roots & strict interlacing are proved in Lean; the permutation bijection itself is an external published bridge).",
        "[ERZ26] Theorem 3.3: bdes-Wilf equivalence of {213, 312} and {132, 231} to {213, 231} (real-rootedness & interlacing of {213, 231}/{132, 312} are proved directly on Equiv.Perm (Fin n)).",
        "[ERZ26] Theorem 3.8: bdes-Wilf equivalence of excluded {132, 213} to {123, 132} (non-real-rootedness of B_7 for {123, 132}/{123, 213} is proved directly on Equiv.Perm (Fin 7)).",
    ],
    "trust_base_and_external_bridge_note": (
        "All model definitions and all 6 headline propositions are isolated in proof-free "
        "`BigDescents/BigDescentStatement.lean` (288L, Mathlib-only imports L1-L5, 0 bare/attr "
        "source thms, 0 kernel thms / 37 kernel decls, 0 proofs/sorry/axiom/native_decide, "
        "Mathlib 4.36 parameterless `P.Splits`) and proved end-to-end inside Lean 4.36.0 + "
        "pinned Mathlib4 (v4.36.0 @ fc4f59e577feb1a4956671bc04ac18aaaf8cd842, standard axioms "
        "{Classical.choice, Quot.sound, propext} only, fail-closed `Lean.collectAxioms` across "
        f"89 principal theorems and required sequential `lake env leanchecker` replay). "
        "All novel claims ({132}/{213} and {231, 321}/{312, 321}), {213, 231}/{132, 312}, "
        "all 4 trivial 2-pattern classes, and the excluded B_7 witness ({123, 132}/{123, 213}) "
        "are proved directly on `Equiv.Perm (Fin n)` with ZERO external bridge; combined with "
        "explicitly attributed prior art ([ERZ26] Thm 4.5 & Alexandersson Oct 2026 {321}) and "
        "published combinatorial bridges ([ERZ26] Thms 2.13, 3.3, 3.8), every class of [ERZ26] "
        "Conjecture 4.4 is closed."
    ),
    "resolved_novel_claims": [
        "Main Theorem 1A (Sole Open Single-Pattern Class Pi = {132} & {213}): For every n >= 0, B_n(t; 132) and B_n(t; 213) have simple strictly negative real roots (hence are real-rooted), with exact degree floor((2n-2)/3) and B_n(0; 132) = n for all n >= 1 (combining 2,223 pure-Nat alternating-bracket certificates via single rfl over 5 lists for n <= 59 with equianharmonic Ferrari-Cauchy two-cut algebraic envelope asymptotics and 13 pure-Int FerrariZBox certs for n >= 60).",
        "Main Theorem 1B (Strict Consecutive Interlacing for Pi = {132} & {213}): For every n >= 2, B_n(t; 132) <_strict B_{n+1}(t; 132) and B_n(t; 213) <_strict B_{n+1}(t; 213) (via the 90-degree operator D_n, cancellation-preserving real-cut bound, derivative-free Vieta + sigma_hi phase trapping, and two-range antitone closure on [60, 74] & [75, inf)).",
        "Main Theorem 2 (Non-Trivial 2-Pattern Class Pi = {231, 321} & {312, 321}): For every n >= 0, B_n(t; 231, 321) and B_n(t; 312, 321) have simple strictly negative real roots with exact degree floor(n/3) and all roots strictly below -5/27, and satisfy strict consecutive interlacing for all n >= 3 (via depressed-cubic partial fractions and exact Bernstein cancellation in r_0 with zero numerical margin loss).",
        "Main Theorem 3 (Companion Closure & Excluded Class Witness): Direct Equiv.Perm (Fin n) proof of {213, 231}/{132, 312} formula, exact -tan^2(j*pi/n) roots & strict interlacing; Jacobi/Favard simple negative roots & strict interlacing for B123Formula; direct Equiv.Perm proofs for all 4 trivial 2-pattern classes (incl. {123, 321} B_4 = (t+1)^2 and B_n = 0 for n >= 5); and direct Equiv.Perm (Fin 7) shifted-Vieta proof that B_7(t; 123, 132) = B_7(t; 123, 213) = t^4 + 16 t^3 + 31 t^2 + 14 t + 2 is NOT real-rooted.",
    ],
    "open_boundaries": [
        "[ERZ26] Conjecture 4.6 (log-concavity of B_n(t; 123, 132) for all n >= 0) remains open.",
        "[ERZ26] Problem 4.2 (|Pi| >= 3 pattern sets) and Problem 4.3 (r-descents for r >= 2) remain open.",
        "A purely combinatorial interlacing-family proof of B_n(t; 132) <_strict B_{n+1}(t; 132) (without contour integration) remains open.",
        "Direct Equiv.Perm (Fin n) bijections for [ERZ26] Theorem 2.13 (identifying bigDescentPoly n {pat123} = B123Formula n), Theorem 3.3 (bdes-Wilf equivalence {213, 312} ~ {213, 231} / {132, 231}), and Theorem 3.8 (excluded {132, 213} ~ {123, 132}) remain open formalization companions (while {132}/{213}, {231, 321}/{312, 321}, {213, 231}/{132, 312}, all 4 trivial 2-pattern classes, and {123, 132}/{123, 213} are proved directly on Equiv.Perm (Fin n) with zero external bridge).",
    ],
}

PATTERNS_S3: dict[str, tuple[int, int, int]] = {
    "123": (0, 1, 2),
    "132": (0, 2, 1),
    "213": (1, 0, 2),
    "231": (1, 2, 0),
    "312": (2, 0, 1),
    "321": (2, 1, 0),
}


# ---------------------------------------------------------------------------
# 1. Exact Multivariate & Univariate Polynomial Arithmetic (0 Floats)
# ---------------------------------------------------------------------------

Mono = tuple[int, ...]
MPoly = dict[Mono, Fraction]


def _mp_clean(p: MPoly) -> MPoly:
    return {m: c for m, c in p.items() if c != 0}


def _mp_const(c: int | Fraction, nvars: int) -> MPoly:
    fc = Fraction(c)
    return {} if fc == 0 else {(0,) * nvars: fc}


def _mp_var(idx: int, nvars: int) -> MPoly:
    e = [0] * nvars
    e[idx] = 1
    return {tuple(e): Fraction(1)}


def _mp_add(a: MPoly, b: MPoly) -> MPoly:
    out = dict(a)
    for m, c in b.items():
        out[m] = out.get(m, Fraction(0)) + c
    return _mp_clean(out)


def _mp_sub(a: MPoly, b: MPoly) -> MPoly:
    out = dict(a)
    for m, c in b.items():
        out[m] = out.get(m, Fraction(0)) - c
    return _mp_clean(out)


def _mp_scale(a: MPoly, k: int | Fraction) -> MPoly:
    fk = Fraction(k)
    if fk == 0:
        return {}
    return {m: c * fk for m, c in a.items()}


def _mp_mul(a: MPoly, b: MPoly) -> MPoly:
    out: MPoly = {}
    for m1, c1 in a.items():
        for m2, c2 in b.items():
            m = tuple(x + y for x, y in zip(m1, m2))
            out[m] = out.get(m, Fraction(0)) + c1 * c2
    return _mp_clean(out)


def _mp_pow(a: MPoly, e: int, nvars: int) -> MPoly:
    res = _mp_const(1, nvars)
    base = a
    k = e
    while k > 0:
        if k & 1:
            res = _mp_mul(res, base)
        base = _mp_mul(base, base)
        k >>= 1
    return res


def _mp_reduce_var_sq(p: MPoly, var_idx: int, replacement: MPoly) -> MPoly:
    """Repeatedly replace x_{var_idx}^2 -> replacement until deg_{var_idx} <= 1."""
    cur = _mp_clean(p)
    while True:
        changed = False
        nxt: MPoly = {}
        for m, c in cur.items():
            if m[var_idx] >= 2:
                changed = True
                m_list = list(m)
                m_list[var_idx] -= 2
                rem = {tuple(m_list): c}
                prod = _mp_mul(rem, replacement)
                for pm, pc in prod.items():
                    nxt[pm] = nxt.get(pm, Fraction(0)) + pc
            else:
                nxt[m] = nxt.get(m, Fraction(0)) + c
        cur = _mp_clean(nxt)
        if not changed:
            return cur


def _poly_trim_int(p: list[int]) -> list[int]:
    out = list(p)
    while out and out[-1] == 0:
        out.pop()
    return out


def _poly_add_int(a: list[int], b: list[int]) -> list[int]:
    n = max(len(a), len(b))
    out = [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]
    return _poly_trim_int(out)


def _poly_mul_int(a: list[int], b: list[int]) -> list[int]:
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                out[i + j] += ai * bj
    return _poly_trim_int(out)


def _poly_shift_int(a: list[int]) -> list[int]:
    return [] if not a else [0] + list(a)


def _poly_eval_frac(coeffs: list[int] | list[Fraction], x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(coeffs):
        acc = acc * x + Fraction(c)
    return acc


def _poly_add_frac(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    n = max(len(a), len(b))
    out = [
        (a[i] if i < len(a) else Fraction(0)) + (b[i] if i < len(b) else Fraction(0))
        for i in range(n)
    ]
    while out and out[-1] == 0:
        out.pop()
    return out


def _poly_sub_frac(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    return _poly_add_frac(a, [-c for c in b])


def _poly_mul_frac(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    if not a or not b:
        return []
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                out[i + j] += ai * bj
    while out and out[-1] == 0:
        out.pop()
    return out


# ---------------------------------------------------------------------------
# 2. Direct Permutation Enumeration & Recurrence Helpers (0-indexed Fin n)
# ---------------------------------------------------------------------------


def bdes_perm(pi: tuple[int, ...]) -> int:
    return sum(1 for k in range(len(pi) - 1) if pi[k] > pi[k + 1] + 1)


def rev_comp_perm(pi: tuple[int, ...]) -> tuple[int, ...]:
    n = len(pi)
    return tuple(n - 1 - pi[n - 1 - k] for k in range(n))


def _contains_pat3(pat: tuple[int, int, int], pi: tuple[int, ...]) -> bool:
    n = len(pi)
    p0, p1, p2 = pat
    c01 = p0 < p1
    c02 = p0 < p2
    c12 = p1 < p2
    for i in range(n):
        vi = pi[i]
        for j in range(i + 1, n):
            vj = pi[j]
            if (vi < vj) != c01:
                continue
            for k in range(j + 1, n):
                vk = pi[k]
                if (vi < vk) == c02 and (vj < vk) == c12:
                    return True
    return False


def enum_big_descent_poly(n: int, pat_names: tuple[str, ...]) -> list[int]:
    pats = [PATTERNS_S3[name] for name in pat_names]
    counts: dict[int, int] = {}
    for pi in itertools.permutations(range(n)):
        if all(not _contains_pat3(p, pi) for p in pats):
            d = bdes_perm(pi)
            counts[d] = counts.get(d, 0) + 1
    if not counts:
        return []
    m = max(counts)
    return _poly_trim_int([counts.get(k, 0) for k in range(m + 1)])


def dp132_table(n_max: int) -> tuple[list[list[int]], list[list[int]]]:
    """Exact integer DP table matching [ERZ26] Lemma 2.2 and BigDescentCombinatorics.dp132Table."""
    b_tbl: list[list[int]] = [[1]]
    bb_tbl: list[list[int]] = [[]]
    for n in range(1, n_max + 1):
        if n == 1:
            bb = [1]
        else:
            prev_b = b_tbl[n - 1]
            prev_bb = bb_tbl[n - 1]
            diff = [
                (prev_b[i] if i < len(prev_b) else 0) - (prev_bb[i] if i < len(prev_bb) else 0)
                for i in range(max(len(prev_b), len(prev_bb)))
            ]
            assert all(x >= 0 for x in diff), f"Negative B - Bbar at n={n}"
            bb = _poly_add_int(prev_bb, _poly_shift_int(_poly_trim_int(diff)))
        if n == 1:
            b = [1]
        else:
            b = _poly_add_int(bb, b_tbl[n - 1])
            conv: list[int] = []
            for i in range(1, n - 1):
                conv = _poly_add_int(conv, _poly_mul_int(b_tbl[i], b_tbl[n - 1 - i]))
            b = _poly_add_int(b, _poly_shift_int(conv))
        b_tbl.append(b)
        bb_tbl.append(bb)
    return b_tbl, bb_tbl


def rec_231_321_table(n_max: int) -> list[list[int]]:
    """Exact [ERZ26] Theorem 3.10 recurrence: B_0=1, B_1=1, B_2=2, B_n = 2 B_{n-1} - (1-t) B_{n-3}."""
    tbl: list[list[int]] = [[1], [1], [2]]
    for n in range(3, n_max + 1):
        p1 = [2 * c for c in tbl[n - 1]]
        p3 = tbl[n - 3]
        m = max(len(p1), len(p3) + 1)
        cur = [0] * m
        for i, c in enumerate(p1):
            cur[i] += c
        for i, c in enumerate(p3):
            cur[i] -= c
            cur[i + 1] += c
        assert all(x >= 0 for x in cur), f"Negative coeff in B231_321 at n={n}"
        tbl.append(_poly_trim_int(cur))
    return tbl[: n_max + 1]


def b213_231_formula(n: int) -> list[int]:
    if n == 0:
        return [1]
    return _poly_trim_int([math.comb(n, 2 * k + 1) for k in range((n + 1) // 2)])


def b123_formula(n: int) -> list[Fraction]:
    if n <= 1:
        return [Fraction(1)]
    out: list[Fraction] = []
    for k in range(n - 1):
        val = Fraction(2 * math.comb(n + 1, k + 2) * math.comb(n - 2, k), n + 1)
        assert val.denominator == 1, f"Non-integer B123 coeff at n={n}, k={k}"
        out.append(val)
    return out


# ---------------------------------------------------------------------------
# 3. Nine Exact 0-Error Mathematical & Certificate Checks (1:1 Parity)
# ---------------------------------------------------------------------------


def check_01_revcomp_and_small_enum() -> dict[str, Any]:
    """Direct S_n permutation enumeration (n = 0..7) vs all recurrences & closed forms."""
    b132_tbl, bb132_tbl = dp132_table(7)
    b231_tbl = rec_231_321_table(7)

    revcomp_checked = 0
    for n in range(7):
        for pi in itertools.permutations(range(n)):
            rc = rev_comp_perm(pi)
            assert rev_comp_perm(rc) == pi
            assert bdes_perm(rc) == bdes_perm(pi)
            if n <= 5:
                for pat in PATTERNS_S3.values():
                    rc_pat = rev_comp_perm(pat)
                    assert _contains_pat3(pat, pi) == _contains_pat3(rc_pat, rc)
            revcomp_checked += 1

    for n in range(8):
        p132 = enum_big_descent_poly(n, ("132",))
        p213 = enum_big_descent_poly(n, ("213",))
        assert p132 == b132_tbl[n], f"132 mismatch at n={n}: {p132} vs {b132_tbl[n]}"
        assert p213 == p132, f"213 != 132 at n={n}"
        if n >= 1:
            assert p132[0] == n
            assert len(p132) - 1 == (2 * n - 2) // 3
            c_n = math.comb(2 * n, n) // (n + 1)
            assert sum(p132) == c_n
            b_n1 = p132[1] if len(p132) > 1 else 0
            assert b_n1 == n * (n - 1) * (n - 2) * (n + 5) // 24
            assert bb132_tbl[n][0] == 1

        p231_321 = enum_big_descent_poly(n, ("231", "321"))
        p312_321 = enum_big_descent_poly(n, ("312", "321"))
        assert p231_321 == b231_tbl[n]
        assert p312_321 == p231_321
        assert (len(p231_321) - 1) == n // 3

        p213_231 = enum_big_descent_poly(n, ("213", "231"))
        p132_312 = enum_big_descent_poly(n, ("132", "312"))
        assert p213_231 == b213_231_formula(n)
        assert p132_312 == p213_231

        p123 = enum_big_descent_poly(n, ("123",))
        assert [Fraction(c) for c in p123] == b123_formula(n)

        p231_312 = enum_big_descent_poly(n, ("231", "312"))
        assert len(p231_312) == 1 and p231_312[0] == (1 if n == 0 else 2 ** (n - 1))

        p123_231 = enum_big_descent_poly(n, ("123", "231"))
        p123_312 = enum_big_descent_poly(n, ("123", "312"))
        assert p123_231 == p123_312 and len(p123_231) <= 2

        p132_321 = enum_big_descent_poly(n, ("132", "321"))
        p213_321 = enum_big_descent_poly(n, ("213", "321"))
        assert p132_321 == p213_321 and len(p132_321) <= 2

        p123_321 = enum_big_descent_poly(n, ("123", "321"))
        if n == 4:
            assert p123_321 == [1, 2, 1]
        elif n >= 5:
            assert p123_321 == []

    assert b132_tbl[0] == [1] and b132_tbl[1] == [1] and b132_tbl[2] == [2] and b132_tbl[3] == [3, 2]
    assert b231_tbl[3] == [3, 1] and b213_231_formula(3) == [3, 1]

    p123_132_7 = enum_big_descent_poly(7, ("123", "132"))
    p123_213_7 = enum_big_descent_poly(7, ("123", "213"))
    assert p123_132_7 == [2, 14, 31, 16, 1]
    assert p123_213_7 == [2, 14, 31, 16, 1]

    return {
        "passed": True,
        "max_abs_error": "0",
        "revcomp_perms_checked_n_0_to_6": revcomp_checked,
        "full_enum_n_range": "0..7",
        "b7_123_132_coeffs": p123_132_7,
        "b4_123_321_coeffs": [1, 2, 1],
    }


def _parse_lean_batches(lean_path: Path) -> list[list[tuple[int, int]]]:
    """Parse batch1_pts..batch5_pts verbatim from BigDescentFiniteCerts.lean."""
    txt = lean_path.read_text(encoding="utf-8")
    all_lists: list[list[tuple[int, int]]] = []
    for k in range(1, 6):
        m = re.search(
            rf"private def batch{k}_pts\s*:\s*List\s*\(List\s*\(ℕ × ℕ\)\)\s*:=\s*\[(.*?)\n\]",
            txt,
            re.S,
        )
        assert m is not None, f"Could not find batch{k}_pts in {lean_path.name}"
        body = m.group(1)
        inner_lists = re.findall(r"\[([^\[\]]+)\]", body)
        for inner in inner_lists:
            pairs = [(int(a), int(b)) for a, b in re.findall(r"\((\d+)\s*,\s*(\d+)\)", inner)]
            assert pairs, f"Empty bracket list in batch{k}_pts"
            all_lists.append(pairs)
    return all_lists


def _nat_hom_eval(coeffs: list[int], p: int, q: int) -> tuple[int, int, int]:
    """Exact mirror of BigDescentFiniteCerts.natHomEval (pure Nat)."""
    even_sum, odd_sum, qp = 0, 0, 1
    for c in reversed(coeffs):
        qp_new = q * qp
        even_new = c * qp_new + p * odd_sum
        odd_new = p * even_sum
        even_sum, odd_sum, qp = even_new, odd_new, qp_new
    return even_sum, odd_sum, qp


def check_02_finite_brackets_3_59_from_lean(repo_root: Path = REPO_ROOT) -> dict[str, Any]:
    """Parse all 2,223 brackets from BigDescentFiniteCerts.lean and verify in pure Nat & Fraction."""
    lean_file = repo_root / "BigDescents" / "BigDescentFiniteCerts.lean"
    all_pts = _parse_lean_batches(lean_file)
    assert len(all_pts) == 57, f"Expected 57 lists (n=3..59), got {len(all_pts)}"

    b_tbl, _ = dp132_table(60)
    total_brackets = 0
    max_p = 0
    max_q = 0

    for offset, pts in enumerate(all_pts):
        n = 3 + offset
        bf = b_tbl[n]
        bg = b_tbl[n + 1]
        df = len(bf) - 1
        dg = len(bg) - 1
        assert df == (2 * n - 2) // 3
        assert dg == (2 * (n + 1) - 2) // 3
        assert dg in (df, df + 1)
        assert len(pts) == df + dg - 1
        is_succ = dg == df + 1

        for i, (p, q) in enumerate(pts):
            assert p > 0 and q > 0
            max_p = max(max_p, p)
            max_q = max(max_q, q)
            if i + 1 < len(pts):
                p2, q2 = pts[i + 1]
                assert p2 * q < p * q2, f"Not strictly decreasing at n={n}, idx={i}"

            k = i // 2
            f_exp = df - k - (i % 2) if is_succ else df - k - 1
            g_exp = df - k if is_succ else df - k - (i % 2)

            ef, of, qpf = _nat_hom_eval(bf, p, q)
            assert qpf == q ** len(bf)
            if f_exp % 2 == 0:
                assert of < ef, f"natSignOk f failed at n={n}, idx={i}"
            else:
                assert ef < of, f"natSignOk f failed at n={n}, idx={i}"

            eg, og, qpg = _nat_hom_eval(bg, p, q)
            assert qpg == q ** len(bg)
            if g_exp % 2 == 0:
                assert og < eg, f"natSignOk g failed at n={n}, idx={i}"
            else:
                assert eg < og, f"natSignOk g failed at n={n}, idx={i}"

            x = -Fraction(p, q)
            vf = _poly_eval_frac(bf, x)
            vg = _poly_eval_frac(bg, x)
            assert Fraction(ef - of, qpf) == vf
            assert Fraction(eg - og, qpg) == vg
            assert ((-1) ** f_exp) * vf > 0
            assert ((-1) ** g_exp) * vg > 0

        total_brackets += len(pts)

    assert total_brackets == 2223
    return {
        "passed": True,
        "max_abs_error": "0",
        "n_range": "3..59",
        "lists_verified": len(all_pts),
        "total_brackets": total_brackets,
        "max_p": max_p,
        "max_p_bits": max_p.bit_length(),
        "max_q": max_q,
        "max_q_bits": max_q.bit_length(),
    }


def check_03_b132_rationalization_and_ferrari_identities() -> dict[str, Any]:
    """Exact polynomial ring verification of rationalization, Ferrari, conjugacy, and d_r-elimination."""
    z = _mp_var(0, 2)
    s = _mp_var(1, 2)
    one2 = _mp_const(1, 2)
    sz = _mp_mul(s, z)
    delta = _mp_add(
        _mp_sub(
            _mp_add(
                _mp_sub(one2, _mp_scale(z, 4)),
                _mp_scale(_mp_mul(s, _mp_pow(z, 2, 2)), 6),
            ),
            _mp_scale(_mp_mul(_mp_pow(s, 2, 2), _mp_pow(z, 3, 2)), 4),
        ),
        _mp_mul(_mp_pow(s, 2, 2), _mp_pow(z, 4, 2)),
    )
    two_s_m1 = _mp_sub(_mp_scale(s, 2), one2)
    p_lin = _mp_add(
        _mp_sub(one2, _mp_scale(sz, 2)),
        _mp_mul(_mp_mul(s, two_s_m1), _mp_pow(z, 2, 2)),
    )
    lhs = _mp_sub(delta, _mp_pow(p_lin, 2, 2))
    rhs = _mp_mul(
        _mp_mul(
            _mp_scale(_mp_mul(_mp_sub(s, one2), z), 4),
            _mp_sub(one2, sz),
        ),
        _mp_add(_mp_sub(_mp_pow(sz, 2, 2), sz), one2),
    )
    assert lhs == rhs, "Rationalization identity failed!"

    X = _mp_var(0, 3)
    sig = _mp_var(1, 3)
    c = _mp_var(2, 3)
    one3 = _mp_const(1, 3)
    tau = _mp_add(one3, _mp_pow(sig, 2, 3))
    c_sq_rep = _mp_add(_mp_add(_mp_pow(tau, 2, 3), tau), one3)

    quartic = _mp_sub(
        _mp_sub(
            _mp_add(_mp_pow(X, 4, 3), _mp_scale(_mp_pow(X, 2, 3), 6)),
            _mp_scale(_mp_mul(_mp_mul(sig, c), X), 8),
        ),
        _mp_const(3, 3),
    )
    f1 = _mp_sub(
        _mp_add(_mp_sub(_mp_pow(X, 2, 3), _mp_scale(_mp_mul(sig, X), 2)), _mp_add(one3, _mp_scale(tau, 2))),
        _mp_scale(c, 2),
    )
    f2 = _mp_add(
        _mp_add(_mp_add(_mp_pow(X, 2, 3), _mp_scale(_mp_mul(sig, X), 2)), _mp_add(one3, _mp_scale(tau, 2))),
        _mp_scale(c, 2),
    )
    diff_ferrari = _mp_reduce_var_sq(_mp_sub(quartic, _mp_mul(f1, f2)), 2, c_sq_rep)
    assert diff_ferrari == {}, "Ferrari quartic factorization failed!"

    norm_id = _mp_sub(_mp_pow(tau, 3, 3), _mp_mul(_mp_pow(sig, 2, 3), c_sq_rep))
    assert norm_id == one3, "Conjugacy identity tau^3 - sig^2 c^2 == 1 failed!"

    dc_sq = _mp_add(_mp_add(_mp_scale(c, 2), tau), _mp_const(2, 3))
    norm_miracle = _mp_add(
        _mp_pow(_mp_sub(_mp_pow(sig, 2, 3), c), 2, 3),
        _mp_mul(_mp_pow(sig, 2, 3), dc_sq),
    )
    diff_miracle = _mp_reduce_var_sq(_mp_sub(norm_miracle, _mp_scale(_mp_pow(tau, 2, 3), 3)), 2, c_sq_rep)
    assert diff_miracle == {}, "d_r-elimination norm identity failed!"

    return {
        "passed": True,
        "max_abs_error": "0",
        "identities_verified": [
            "Delta(z,s) - P_lin(z,s)^2 == 4(s-1)z(1-sz)(s^2 z^2 - sz + 1)",
            "X^4 + 6X^2 - 8*sig*c*X - 3 == (X^2 - 2*sig*X + 1+2*tau-2c)(X^2 + 2*sig*X + 1+2*tau+2c)",
            "tau^3 - sig^2 * (tau^2 + tau + 1) == 1",
            "(sig^2 - c)^2 + sig^2 * (2c + tau + 2) == 3 * tau^2",
        ],
    }


def check_04_b132_tail_radical_sandwiches() -> dict[str, Any]:
    """Exact polynomial verification in Q[w] (w = tau - 5 >= 0) of (S1)-(S4) sandwiches."""
    w = _mp_var(0, 1)
    tau = _mp_add(_mp_const(5, 1), w)
    one = _mp_const(1, 1)
    c_sq = _mp_add(_mp_add(_mp_pow(tau, 2, 1), tau), one)

    s1_hi = _mp_sub(
        _mp_pow(_mp_add(_mp_add(_mp_scale(_mp_pow(tau, 2, 1), 8), _mp_scale(tau, 4)), _mp_const(3, 1)), 2, 1),
        _mp_scale(_mp_mul(_mp_pow(tau, 2, 1), c_sq), 64),
    )
    assert s1_hi and all(coeff > 0 for coeff in s1_hi.values()), "(S1) upper failed"

    s1_lo = _mp_sub(
        _mp_scale(_mp_mul(_mp_pow(tau, 4, 1), c_sq), 256),
        _mp_pow(
            _mp_sub(
                _mp_add(
                    _mp_add(_mp_scale(_mp_pow(tau, 3, 1), 16), _mp_scale(_mp_pow(tau, 2, 1), 8)),
                    _mp_scale(tau, 6),
                ),
                _mp_const(3, 1),
            ),
            2,
            1,
        ),
    )
    assert s1_lo and all(coeff > 0 for coeff in s1_lo.values()), "(S1) lower failed"

    s4_hi = _mp_sub(
        _mp_mul(tau, _mp_pow(_mp_sub(_mp_scale(tau, 2), one), 2, 1)),
        _mp_scale(_mp_mul(_mp_pow(tau, 2, 1), _mp_sub(tau, one)), 4),
    )
    assert s4_hi == tau, "(S4) upper identity failed"

    s4_lo = _mp_sub(
        _mp_scale(_mp_mul(_mp_pow(tau, 4, 1), _mp_sub(tau, one)), 16),
        _mp_mul(
            tau,
            _mp_pow(_mp_sub(_mp_sub(_mp_scale(_mp_pow(tau, 2, 1), 4), _mp_scale(tau, 2)), one), 2, 1),
        ),
    )
    assert s4_lo and all(coeff > 0 for coeff in s4_lo.values()), "(S4) lower failed"

    return {
        "passed": True,
        "max_abs_error": "0",
        "tau_domain": "tau >= 5 (all shifted polynomials in w = tau - 5 strictly positive)",
        "sandwiches_verified": ["S1_upper", "S1_lower", "S4_upper", "S4_lower"],
    }


def _jbeta_exact(n: int, k: int, p: int) -> Fraction:
    """Exact rational value of Jbeta n k p matching BigDescentBounds.lean / BigDescentInterlacing.lean."""
    num = 1
    for odd in range(1, 2 * k + 2, 2):
        num *= odd
    den = 1
    for j in range(1, k + 1):
        den *= 2 * n + 2 * j
    val = Fraction(num, den)
    for m in range(k, p):
        val = val * Fraction(2 * n + 2 * m - 2 * k - 1, 2 * n + 2 * m + 2)
    return val


def _exp_neg_upper_bound(x: Fraction, m: int) -> Fraction:
    """Exact rational upper bound exp(-x) <= 1 / sum_{j=0}^{m-1} x^j / j! for x >= 0 (mirrors Finset.range m)."""
    s = Fraction(0)
    term = Fraction(1)
    for j in range(m):
        if j > 0:
            term = term * x / j
        s += term
    return Fraction(1, 1) / s


def check_05_b132_two_range_antitone_closure() -> dict[str, Any]:
    """Exact Fraction verification of EVERY rational cap & eB^2 + eD^2 < 1 in BigDescentInterlacing.lean."""
    j60_caps = {
        (1, 2): Fraction(24, 1000),
        (2, 2): Fraction(1, 1000),
        (2, 3): Fraction(1, 1000),
        (2, 4): Fraction(1, 1000),
        (3, 3): Fraction(6, 100000),
        (3, 4): Fraction(6, 100000),
        (4, 4): Fraction(4, 1000000),
        (5, 5): Fraction(4, 10000000),
    }
    for (k, p), cap in j60_caps.items():
        assert _jbeta_exact(60, k, p) <= cap, f"Jbeta(60,{k},{p}) exceeded cap"

    c74_caps = {
        (2, 2): Fraction(361, 100),
        (2, 3): Fraction(345, 100),
        (3, 3): Fraction(1215, 100),
        (3, 4): Fraction(1150, 100),
        (4, 4): Fraction(5210, 100),
        (5, 5): Fraction(27200, 100),
    }
    for (k, p), cap in c74_caps.items():
        assert Fraction(74**k) * _jbeta_exact(74, k, p) <= cap, f"74^{k}*Jbeta(74,{k},{p}) exceeded cap"

    assert _jbeta_exact(75, 1, 2) <= Fraction(20, 1000)
    assert _jbeta_exact(75, 2, 4) <= Fraction(7, 10000)

    exp_checks = [
        (Fraction(535, 1000) * Fraction(3846, 1000), 10, Fraction(128, 1000)),
        (Fraction(535, 1000) * Fraction(3854, 1000), 10, Fraction(1275, 10000)),
        (Fraction(535, 1000) * Fraction(48, 10), 10, Fraction(80, 1000)),
        (Fraction(500, 1000) * Fraction(519, 100), 10, Fraction(78, 1000)),
        (Fraction(132, 100) * Fraction(9, 10), 8, Fraction(31, 100)),
        (Fraction(7, 1), 6, Fraction(1, 100)),
    ]
    for x, m, cap in exp_checks:
        assert _exp_neg_upper_bound(x, m) <= cap, f"exp(-{x}) cap {cap} failed"

    assert Fraction(3846, 1000) ** 3 <= Fraction(245, 100) * 24 / (1 + Fraction(2, 60))
    assert Fraction(3854, 1000) ** 3 <= Fraction(245, 100) * 24 / (1 + Fraction(2, 75))
    assert Fraction(384, 100) ** 3 <= Fraction(245, 100) * 24 / (1 + Fraction(2, 60))

    def eval_L_pair(
        N1: int,
        S_lo: Fraction,
        A_c: Fraction,
        Q2_c: Fraction,
        Q1_c: Fraction,
        KA_c: Fraction,
        KB_c: Fraction,
        g_lo: Fraction,
        c_can: Fraction,
        exp_cap: Fraction,
        J12: Fraction,
        J24: Fraction,
        C22: Fraction,
        C23: Fraction,
        C33: Fraction,
        C34: Fraction,
        C44: Fraction,
        C55: Fraction,
    ) -> tuple[Fraction, Fraction]:
        assert 2 * KA_c <= g_lo * (2 * KA_c * S_lo + KB_c)
        qh = Q2_c / (S_lo**2) + Q1_c / (N1 * S_lo)
        c0 = Fraction(2 * (N1 + 1), 2 * N1 - 1) + Fraction(3, 1) / ((2 - Fraction(1, N1)) * S_lo)
        eb = (
            Fraction(1, 2)
            * (
                A_c * J12
                + C22 * qh
                + (A_c**2) * J24
                + 2 * A_c * C34 * qh / N1
                + C44 * (qh**2)
            )
            + exp_cap * (2 * KA_c * S_lo + KB_c)
        )
        ed = (
            Fraction(1, 2)
            * (
                A_c * (c0 * J12 + C23 / (S_lo * N1))
                + (c0 * C23 + C33 / S_lo) * qh
                + (A_c**2) * (c0 * J24 + C34 / (S_lo * (N1**2)))
                + 2 * A_c * (c0 * C34 + C44 / S_lo) * qh / N1
                + (c0 * C44 + C55 / S_lo) * (qh**2)
            )
            + c_can * exp_cap * (2 * KA_c * S_lo + KB_c)
            + exp_cap * (KA_c + Fraction(3, 2) * KB_c / S_lo)
        )
        return eb, ed

    lo_lb_common = Fraction(3, 1) * (1 - Fraction(605, 1000) * Fraction(92, 1000)) / (2 * Fraction(48, 10))
    assert Fraction(3, 1) / ((2 - Fraction(1, 60)) * Fraction(3846, 1000)) - Fraction(535, 1000) + Fraction(92, 1000) <= Fraction(31, 100)
    assert Fraction(605, 1000) - lo_lb_common <= Fraction(31, 100)
    eb_La1, ed_La1 = eval_L_pair(
        60, Fraction(3846, 1000), Fraction(215, 100), Fraction(62, 100), Fraction(360, 100),
        Fraction(35, 100), Fraction(31, 100), Fraction(535, 1000), Fraction(31, 100), Fraction(128, 1000),
        Fraction(24, 1000), Fraction(1, 1000),
        Fraction(361, 100), Fraction(345, 100), Fraction(1215, 100),
        Fraction(1150, 100), Fraction(5210, 100), Fraction(27200, 100),
    )
    assert eb_La1 <= Fraction(627, 1000) and ed_La1 <= Fraction(770, 1000)
    assert eb_La1**2 + ed_La1**2 < 1

    assert Fraction(3, 1) / ((2 - Fraction(1, 75)) * Fraction(3854, 1000)) - Fraction(535, 1000) + Fraction(92, 1000) <= Fraction(31, 100)
    eb_La2, ed_La2 = eval_L_pair(
        75, Fraction(3854, 1000), Fraction(215, 100), Fraction(62, 100), Fraction(360, 100),
        Fraction(35, 100), Fraction(31, 100), Fraction(535, 1000), Fraction(31, 100), Fraction(1275, 10000),
        Fraction(20, 1000), Fraction(7, 10000),
        Fraction(15, 4), Fraction(15, 4), Fraction(105, 8),
        Fraction(105, 8), Fraction(945, 16), Fraction(10395, 32),
    )
    assert eb_La2 <= Fraction(616, 1000) and ed_La2 <= Fraction(762, 1000)
    assert eb_La2**2 + ed_La2**2 < 1

    eb_Lb, ed_Lb = eval_L_pair(
        60, Fraction(48, 10), Fraction(215, 100), Fraction(62, 100), Fraction(360, 100),
        Fraction(35, 100), Fraction(31, 100), Fraction(535, 1000), Fraction(605, 1000), Fraction(80, 1000),
        Fraction(24, 1000), Fraction(1, 1000),
        Fraction(15, 4), Fraction(15, 4), Fraction(105, 8),
        Fraction(105, 8), Fraction(945, 16), Fraction(10395, 32),
    )
    assert eb_Lb <= Fraction(47, 100) and ed_Lb <= Fraction(58, 100)
    assert eb_Lb**2 + ed_Lb**2 < 1

    eb_ML, ed_ML = eval_L_pair(
        60, Fraction(519, 100), Fraction(220, 100), Fraction(68, 100), Fraction(460, 100),
        Fraction(35, 100), Fraction(31, 100), Fraction(500, 1000), Fraction(605, 1000), Fraction(78, 1000),
        Fraction(24, 1000), Fraction(1, 1000),
        Fraction(15, 4), Fraction(15, 4), Fraction(105, 8),
        Fraction(105, 8), Fraction(945, 16), Fraction(10395, 32),
    )
    assert eb_ML <= Fraction(48, 100) and ed_ML <= Fraction(58, 100)
    assert eb_ML**2 + ed_ML**2 < 1

    J12, J22, J23, J24 = j60_caps[(1, 2)], j60_caps[(2, 2)], j60_caps[(2, 3)], j60_caps[(2, 4)]
    J33, J34, J44, J55 = j60_caps[(3, 3)], j60_caps[(3, 4)], j60_caps[(4, 4)], j60_caps[(5, 5)]
    anr60 = Fraction(2 * 61, 2 * 60 - 1)

    def eval_cbox_neg(
        A_c: Fraction, Q_c: Fraction, KA_c: Fraction, KB_c: Fraction,
        R_lo: Fraction, R_ub: Fraction, S_lb: Fraction, cot_ub: Fraction,
        c_lo: Fraction, c_hi: Fraction, eRb: Fraction, eRpow: Fraction,
    ) -> tuple[Fraction, Fraction]:
        eb = Fraction(1, 2) * (
            A_c * J12 + Q_c * J22 + (A_c**2) * J24 + 2 * A_c * Q_c * J34 + (Q_c**2) * J44
        ) + eRb
        c0 = anr60 + 3 * cot_ub / (2 * 60 - 1)
        c_can = max(abs(anr60 * R_ub - c_lo), abs(R_lo - c_hi)) / S_lb
        ed = Fraction(1, 2) * (
            A_c * (c0 * J12 + cot_ub * J23)
            + Q_c * (c0 * J23 + cot_ub * J33)
            + (A_c**2) * (c0 * J24 + cot_ub * J34)
            + 2 * A_c * Q_c * (c0 * J34 + cot_ub * J44)
            + (Q_c**2) * (c0 * J44 + cot_ub * J55)
        ) + c_can * eRb + (eRpow * R_ub / S_lb) * (KA_c + Fraction(3, 2 * 62) * KB_c)
        return eb, ed

    def eval_cbox_pos(
        A_c: Fraction, Q_c: Fraction, S_lb: Fraction, cot_ub: Fraction,
        c_can: Fraction, eRb: Fraction,
    ) -> tuple[Fraction, Fraction]:
        eb = Fraction(1, 2) * (
            A_c * J12 + Q_c * J22 + (A_c**2) * J24 + 2 * A_c * Q_c * J34 + (Q_c**2) * J44
        ) + eRb
        c0 = anr60 + 3 * cot_ub / (2 * 60 - 1)
        ed = Fraction(1, 2) * (
            A_c * (c0 * J12 + cot_ub * J23)
            + Q_c * (c0 * J23 + cot_ub * J33)
            + (A_c**2) * (c0 * J24 + cot_ub * J34)
            + 2 * A_c * Q_c * (c0 * J34 + cot_ub * J44)
            + (Q_c**2) * (c0 * J44 + cot_ub * J55)
        ) + (c_can / S_lb) * eRb
        return eb, ed

    assert Fraction(1, 100) * (Fraction(42, 100) * 60 + Fraction(31, 100)) <= Fraction(26, 100)
    eb_M1, ed_M1 = eval_cbox_neg(
        Fraction(245, 100), Fraction(26, 1), Fraction(21, 100), Fraction(31, 100),
        Fraction(670, 1000), Fraction(868, 1000), Fraction(248, 1000), Fraction(390, 100),
        Fraction(71, 100), Fraction(985, 1000), Fraction(26, 100), Fraction(1, 100),
    )
    assert eb_M1 <= Fraction(32, 100) and ed_M1 <= Fraction(45, 100)

    assert Fraction(1, 100) * (Fraction(60, 100) * 60 + Fraction(31, 100)) <= Fraction(37, 100)
    eb_M2, ed_M2 = eval_cbox_neg(
        Fraction(275, 100), Fraction(102, 10), Fraction(30, 100), Fraction(31, 100),
        Fraction(595, 1000), Fraction(702, 1000), Fraction(640, 1000), Fraction(114, 100),
        Fraction(34, 100), Fraction(755, 1000), Fraction(37, 100), Fraction(1, 100),
    )
    assert eb_M2 <= Fraction(45, 100) and ed_M2 <= Fraction(35, 100)

    assert Fraction(1, 100) * Fraction(185, 100) <= Fraction(2, 100)
    eb_M3, ed_M3 = eval_cbox_pos(
        Fraction(275, 100), Fraction(76, 10), Fraction(880, 1000), Fraction(42, 100),
        anr60 * Fraction(750, 1000) + Fraction(40, 100), Fraction(2, 100),
    )
    assert eb_M3 <= Fraction(10, 100) and ed_M3 <= Fraction(15, 100)

    assert Fraction(1, 100) * Fraction(70, 100) <= Fraction(1, 100)
    eb_M4, ed_M4 = eval_cbox_pos(
        Fraction(302, 100), Fraction(85, 10), Fraction(860, 1000), Fraction(49, 100),
        anr60 * Fraction(878, 1000) + Fraction(44, 100), Fraction(1, 100),
    )
    assert eb_M4 <= Fraction(10, 100) and ed_M4 <= Fraction(15, 100)

    eb_R, ed_R = eval_cbox_pos(
        Fraction(315, 100), Fraction(920, 100), Fraction(866, 1000), Fraction(58, 100),
        anr60 + Fraction(1, 2), Fraction(31, 100) * Fraction(58, 100),
    )
    assert eb_R <= Fraction(25, 100) and ed_R <= Fraction(40, 100)

    cbox_caps = {
        "M1": (Fraction(32, 100), Fraction(45, 100)),
        "M2": (Fraction(45, 100), Fraction(35, 100)),
        "M3": (Fraction(10, 100), Fraction(15, 100)),
        "M4": (Fraction(10, 100), Fraction(15, 100)),
        "R": (Fraction(25, 100), Fraction(40, 100)),
    }
    for name, (eb_c, ed_c) in cbox_caps.items():
        assert eb_c**2 + ed_c**2 < 1, f"{name} cap failed eB^2 + eD^2 < 1"

    return {
        "passed": True,
        "max_abs_error": "0",
        "cbox_full_parity_M1_M4_R": True,
        "La_60_74_eB2_plus_eD2_exact_lt_1": str(eb_La1**2 + ed_La1**2 < 1),
        "La_60_74_cap_sum_sq": f"{Fraction(627, 1000)**2 + Fraction(770, 1000)**2}",
        "La_75_inf_cap_sum_sq": f"{Fraction(616, 1000)**2 + Fraction(762, 1000)**2}",
        "Lb_cap_sum_sq": f"{Fraction(47, 100)**2 + Fraction(58, 100)**2}",
        "ML_cap_sum_sq": f"{Fraction(48, 100)**2 + Fraction(58, 100)**2}",
        "R_cap_sum_sq": f"{Fraction(25, 100)**2 + Fraction(40, 100)**2}",
    }


def check_06_b231_321_bernstein_and_cubic_identities() -> dict[str, Any]:
    """Exact polynomial verification of {231, 321} depressed-cubic identities & Bernstein positivity."""
    r = _mp_var(0, 1)
    one = _mp_const(1, 1)
    two_r = _mp_scale(r, 2)
    two_r_p1 = _mp_add(two_r, one)
    three_m_2r = _mp_sub(_mp_const(3, 1), two_r)
    four_r_p3 = _mp_add(_mp_scale(r, 4), _mp_const(3, 1))

    id1_lhs = _mp_sub(_mp_scale(two_r_p1, 27), _mp_scale(_mp_pow(r, 3, 1), 32))
    id1_rhs = _mp_mul(three_m_2r, _mp_pow(four_r_p3, 2, 1))
    assert id1_lhs == id1_rhs, "s231 > 32/27 factorization failed"

    quad = _mp_sub(_mp_add(one, r), _mp_pow(r, 2, 1))
    bern_lhs = _mp_sub(
        _mp_mul(_mp_pow(two_r_p1, 3, 1), quad),
        _mp_pow(_mp_add(r, one), 2, 1),
    )
    bern_terms = [
        (13, 4, 0),
        (283, 3, 1),
        (267, 2, 2),
        (88, 1, 3),
        (10, 0, 4),
    ]
    bern_sum: MPoly = {}
    for coef, a, b in bern_terms:
        t = _mp_scale(_mp_mul(_mp_pow(two_r, a, 1), _mp_pow(three_m_2r, b, 1)), coef)
        bern_sum = _mp_add(bern_sum, t)
    bern_rhs = _mp_scale(_mp_mul(r, bern_sum), Fraction(1, 162))
    assert bern_lhs == bern_rhs, "Bernstein witness identity failed!"

    re_lhs = _mp_add(
        _mp_mul(_mp_sub(_mp_const(6, 1), _mp_scale(r, 7)), two_r_p1),
        _mp_scale(_mp_pow(r, 2, 1), 8),
    )
    re_rhs = _mp_mul(three_m_2r, _mp_add(_mp_scale(r, 3), _mp_const(2, 1)))
    assert re_lhs == re_rhs, "Re(c_cpx) numerator identity failed"

    tbl = rec_231_321_table(60)
    for n, p in enumerate(tbl):
        assert len(p) - 1 == n // 3
        assert p[-1] > 0

    return {
        "passed": True,
        "max_abs_error": "0",
        "bernstein_coefficients": [13, 283, 267, 88, 10],
        "recurrence_degree_verified_n_range": "0..60",
    }


def check_07_b213_231_and_b123_favard_identities() -> dict[str, Any]:
    """Exact polynomial verification of {213, 231} odd-binomial & {123} 3-term Favard identities."""
    re_p: list[int] = [1]
    im_p: list[int] = []
    for n in range(1, 26):
        u_im = [0] + im_p
        u_re = [0] + re_p
        new_re = [
            (re_p[k] if k < len(re_p) else 0) - (u_im[k] if k < len(u_im) else 0)
            for k in range(max(len(re_p), len(u_im)))
        ]
        new_im = [
            (im_p[k] if k < len(im_p) else 0) + (u_re[k] if k < len(u_re) else 0)
            for k in range(max(len(im_p), len(u_re)))
        ]
        re_p, im_p = _poly_trim_int(new_re), _poly_trim_int(new_im)
        b_odd = b213_231_formula(n)
        expected_im = [0] * (2 * len(b_odd))
        for k, ck in enumerate(b_odd):
            expected_im[2 * k + 1] = ((-1) ** k) * ck
        assert im_p == _poly_trim_int(expected_im), f"(1+iu)^{n} imag identity failed"

    one_m_t_sq = [Fraction(1), Fraction(-2), Fraction(1)]
    for n in range(3, 41):
        bn_m1 = b123_formula(n - 1)
        bn = b123_formula(n)
        bn_p1 = b123_formula(n + 1)
        assert len(bn) - 1 == n - 2
        assert bn[-1] == Fraction(2)
        assert bn[0] == Fraction(n)

        lhs = [Fraction((n + 2) * (2 * n - 1)) * c for c in bn_p1]
        mid = _poly_mul_frac([Fraction(4 * n * n + 2), Fraction(4 * n * n - 4)], bn)
        sub = _poly_mul_frac(
            [Fraction((n - 2) * (2 * n + 1)) * c for c in one_m_t_sq],
            bn_m1,
        )
        rhs = _poly_sub_frac(mid, sub)
        assert lhs == rhs, f"B123 3-term Favard recurrence failed at n={n}"

    N = _mp_var(0, 2)
    K = _mp_var(1, 2)

    def lin(a: int, b: int, c: int) -> MPoly:
        return _mp_add(_mp_add(_mp_scale(N, a), _mp_scale(K, b)), _mp_const(c, 2))

    hs1 = _mp_mul(_mp_mul(lin(1, 0, 1), lin(1, 0, 0)), _mp_mul(lin(1, 0, -1), lin(1, 0, -2)))
    hs2 = _mp_mul(_mp_mul(lin(1, 0, 0), lin(1, 0, -2)), _mp_mul(lin(1, -1, 0), lin(1, -1, -1)))
    hs3 = _mp_mul(_mp_mul(lin(1, 0, 0), lin(1, 0, -2)), _mp_mul(lin(0, 1, 2), lin(0, 1, 0)))
    hs4 = _mp_mul(_mp_mul(lin(1, -1, 0), _mp_pow(lin(1, -1, -1), 2, 2)), lin(1, -1, -2))
    hs5 = _mp_mul(_mp_mul(lin(0, 1, 2), lin(1, -1, 0)), _mp_mul(lin(0, 1, 0), lin(1, -1, -1)))
    hs6 = _mp_mul(_mp_mul(lin(0, 1, 2), lin(0, 1, 1)), _mp_mul(lin(0, 1, 0), lin(0, 1, -1)))

    lhs_sym = _mp_mul(_mp_mul(lin(1, 0, 2), lin(2, 0, -1)), hs1)
    t1 = _mp_mul(_mp_add(_mp_scale(_mp_pow(N, 2, 2), 4), _mp_const(2, 2)), hs2)
    t2 = _mp_mul(_mp_sub(_mp_scale(_mp_pow(N, 2, 2), 4), _mp_const(4, 2)), hs3)
    s_fac = _mp_mul(lin(1, 0, -2), lin(2, 0, 1))
    rhs_sym = _mp_sub(
        _mp_add(t1, t2),
        _mp_mul(s_fac, _mp_add(_mp_sub(hs4, _mp_scale(hs5, 2)), hs6)),
    )
    assert lhs_sym == rhs_sym, "Symbolic bivariate B123 Favard identity failed!"

    return {
        "passed": True,
        "max_abs_error": "0",
        "b213_231_complex_identity_n_range": "1..25",
        "b123_favard_recurrence_n_range": "3..40",
        "b123_symbolic_bivariate_identity": True,
    }


def check_08_b7_excluded_shifted_vieta_witness() -> dict[str, Any]:
    """Exact algebraic verification of B_7(t; 123, 132) non-real-rootedness via shifted-Vieta."""
    s = _mp_var(0, 1)
    one = _mp_const(1, 1)

    b7_neg_s = _mp_add(
        _mp_sub(
            _mp_add(
                _mp_sub(_mp_pow(s, 4, 1), _mp_scale(_mp_pow(s, 3, 1), 16)),
                _mp_scale(_mp_pow(s, 2, 1), 31),
            ),
            _mp_scale(s, 14),
        ),
        _mp_const(2, 1),
    )
    quad = _mp_add(_mp_sub(_mp_scale(_mp_pow(s, 2, 1), 19), _mp_scale(s, 12)), _mp_const(2, 1))
    decomp = _mp_add(
        _mp_mul(_mp_sub(one, s), quad),
        _mp_mul(_mp_pow(s, 3, 1), _mp_add(s, _mp_const(3, 1))),
    )
    assert b7_neg_s == decomp, "B_7(-s) positivity decomposition failed"

    sq_form = _mp_add(
        _mp_scale(_mp_pow(_mp_sub(s, _mp_const(Fraction(6, 19), 1)), 2, 1), 19),
        _mp_const(Fraction(2, 19), 1),
    )
    assert quad == sq_form, "19 s^2 - 12 s + 2 square completion failed"

    neg1_m_x = _mp_sub(_mp_const(-1, 1), s)
    b7_shifted = _mp_add(
        _mp_add(
            _mp_add(
                _mp_add(_mp_pow(neg1_m_x, 4, 1), _mp_scale(_mp_pow(neg1_m_x, 3, 1), 16)),
                _mp_scale(_mp_pow(neg1_m_x, 2, 1), 31),
            ),
            _mp_scale(neg1_m_x, 14),
        ),
        _mp_const(2, 1),
    )
    expected_shifted = {
        (0,): Fraction(4),
        (1,): Fraction(4),
        (2,): Fraction(-11),
        (3,): Fraction(-12),
        (4,): Fraction(1),
    }
    assert b7_shifted == expected_shifted, f"B_7(-1-x) mismatch: {b7_shifted}"
    assert b7_shifted[(2,)] == Fraction(-11) < 0

    b7_deriv = [14, 62, 48, 4]
    assert _poly_eval_frac(b7_deriv, Fraction(-1)) == Fraction(-4) < 0
    assert _poly_eval_frac(b7_deriv, Fraction(0)) == Fraction(14) > 0

    return {
        "passed": True,
        "max_abs_error": "0",
        "b7_coeffs": [2, 14, 31, 16, 1],
        "b7_shifted_at_neg1_minus_x": [4, 4, -11, -12, 1],
        "shifted_vieta_e2": -11,
        "rolle_b7_prime_neg1": -4,
        "rolle_b7_prime_0": 14,
    }


def check_09_erdos_szekeres_and_gen123_132() -> dict[str, Any]:
    """Verify Erdos-Szekeres Fin 5 pigeonhole & gen123_132L 2-way decomposition."""
    def gen123_132(n: int) -> list[list[int]]:
        if n == 0:
            return [[]]
        if n == 1:
            return [[0]]
        prev = gen123_132(n - 1)
        out: list[list[int]] = []
        for l in prev:
            out.append([n - 1] + l)
            out.append([n - 2] + [x if x < n - 2 else n - 1 for x in l])
        return out

    for n in range(1, 8):
        g = gen123_132(n)
        assert len(g) == 2 ** (n - 1)
        counts: dict[int, int] = {}
        for l in g:
            assert sorted(l) == list(range(n))
            t = tuple(l)
            assert not _contains_pat3(PATTERNS_S3["123"], t)
            assert not _contains_pat3(PATTERNS_S3["132"], t)
            d = bdes_perm(t)
            counts[d] = counts.get(d, 0) + 1
        poly_g = _poly_trim_int([counts.get(k, 0) for k in range(max(counts) + 1)])
        assert poly_g == enum_big_descent_poly(n, ("123", "132"))
        if n == 7:
            assert poly_g == [2, 14, 31, 16, 1]

    for pi in itertools.permutations(range(5)):
        assert _contains_pat3(PATTERNS_S3["123"], pi) or _contains_pat3(PATTERNS_S3["321"], pi)

    return {
        "passed": True,
        "max_abs_error": "0",
        "gen123_132_n_range": "1..7",
        "gen123_132_size_at_7": 64,
        "erdos_szekeres_s5_verified": 120,
    }


# ---------------------------------------------------------------------------
# 4. Static Lean 4 Source & DAG Audit, Statement Purity, Live Kernel & Logs
# ---------------------------------------------------------------------------


def _strip_lean_comments_and_strings(text: str) -> str:
    """Strip nested Lean /- ... -/ block comments, -- line comments, and string literals."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_str = False
                out.append(" ")
            elif ch == "\n":
                out.append("\n")
            i += 1
            continue
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
                continue
            if ch == "-" and nxt == "/":
                depth -= 1
                i += 2
                continue
            if ch == "\n":
                out.append("\n")
            i += 1
            continue
        if ch == "/" and nxt == "-":
            depth = 1
            i += 2
            continue
        if ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                i += 1
            continue
        if ch == '"':
            in_str = True
            out.append(" ")
            i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def _find_forbidden_lean_tokens(
    stripped_code: str, keywords: tuple[str, ...] = FORBIDDEN_LEAN_KEYWORDS
) -> list[str]:
    hits: list[str] = []
    for kw in keywords:
        if re.search(rf"\b{re.escape(kw)}\b", stripped_code):
            hits.append(kw)
    return hits



def audit_lean_sources_static(repo_root: Path = REPO_ROOT) -> dict[str, Any]:
    """Static audit of all 15 BigDescents Lean modules, thin barrel, Statement purity, check_axioms, and manifest."""
    bare_re = re.compile(r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\b")
    attr_re = re.compile(r"^\s*(?:@\[[^\]]+\]\s*)*(?:private\s+|protected\s+)?(?:theorem|lemma)\b")

    per_file: dict[str, dict[str, Any]] = {}
    statement_purity: dict[str, Any] = {}
    total_lines = 0
    total_bare = 0
    total_attr = 0
    violations: list[str] = []
    module_order = ["BigDescents." + Path(rel_path).stem for rel_path in LEAN_MODULE_SPECS]
    order_idx = {mod: idx for idx, mod in enumerate(module_order)}

    for rel_path, spec in LEAN_MODULE_SPECS.items():
        fp = repo_root / rel_path
        if not fp.is_file():
            violations.append(f"Missing Lean file: {rel_path}")
            continue
        raw = fp.read_text(encoding="utf-8")
        lines = raw.splitlines()
        stripped = _strip_lean_comments_and_strings(raw)
        stripped_lines = stripped.splitlines()
        bare_cnt = sum(1 for ln in stripped_lines if bare_re.match(ln))
        attr_cnt = sum(1 for ln in stripped_lines if attr_re.match(ln))
        bad_kws = _find_forbidden_lean_tokens(stripped)
        if bad_kws:
            violations.append(f"Forbidden Lean keywords in {rel_path}: {bad_kws}")
        if len(lines) != spec["lines"]:
            violations.append(f"Line count mismatch in {rel_path}: {len(lines)} != {spec['lines']}")
        if bare_cnt != spec["bare_src_thms"]:
            violations.append(f"Bare theorem/lemma count mismatch in {rel_path}: {bare_cnt} != {spec['bare_src_thms']}")
        if attr_cnt != spec["attr_src_thms"]:
            violations.append(f"Attr theorem/lemma count mismatch in {rel_path}: {attr_cnt} != {spec['attr_src_thms']}")
        missing_syms = [
            sym
            for sym in spec["required_symbols"]
            if not re.search(rf"\b{re.escape(sym)}\b", stripped)
        ]
        if missing_syms:
            violations.append(f"Missing symbols in {rel_path}: {missing_syms}")

        import_lines = [ln.strip() for ln in stripped_lines if ln.strip().startswith("import ")]
        local_imports = tuple(
            imp.split()[1] for imp in import_lines if imp.startswith("import BigDescents.")
        )
        if local_imports != spec["expected_local_imports"]:
            violations.append(
                f"Local imports mismatch in {rel_path}: {local_imports} != {spec['expected_local_imports']}"
            )
        cur_mod = "BigDescents." + Path(rel_path).stem
        for dep in local_imports:
            if dep not in order_idx or order_idx[dep] >= order_idx[cur_mod]:
                violations.append(f"Non-acyclic import edge {cur_mod} -> {dep}")

        if spec.get("is_statement_module"):
            non_mathlib_imports = [imp for imp in import_lines if not imp.startswith("import Mathlib.")]
            stmt_bad = _find_forbidden_lean_tokens(stripped, STATEMENT_FORBIDDEN_TOKENS)
            has_prop_specs = ": Prop" in stripped
            if not import_lines:
                violations.append(f"Statement module {rel_path} has no import lines")
            if non_mathlib_imports:
                violations.append(f"Statement module {rel_path} has non-Mathlib imports: {non_mathlib_imports}")
            if stmt_bad:
                violations.append(f"Statement module {rel_path} contains proof/forbidden tokens: {stmt_bad}")
            if not has_prop_specs:
                violations.append(f"Statement module {rel_path} missing ': Prop' specification declarations")
            statement_purity = {
                "path": rel_path,
                "lines": len(lines),
                "imports": import_lines,
                "mathlib_only_imports": bool(import_lines) and not non_mathlib_imports,
                "forbidden_statement_tokens": stmt_bad,
                "has_prop_specs": has_prop_specs,
                "zero_proofs": (bare_cnt == 0 and attr_cnt == 0 and not stmt_bad),
            }

        total_lines += len(lines)
        total_bare += bare_cnt
        total_attr += attr_cnt
        per_file[rel_path] = {
            "lines": len(lines),
            "bare_src_thms": bare_cnt,
            "attr_src_thms": attr_cnt,
            "kernel_theorems": spec["kernel_theorems"],
            "kernel_declarations": spec["kernel_declarations"],
            "local_imports": list(local_imports),
            "forbidden_keywords": bad_kws,
            "missing_symbols": missing_syms,
        }

    barrel_fp = repo_root / BARREL_REL
    barrel_lines_count = 0
    if not barrel_fp.is_file():
        violations.append(f"Missing library barrel: {BARREL_REL}")
    else:
        barrel_raw = barrel_fp.read_text(encoding="utf-8")
        barrel_lines_count = len(barrel_raw.splitlines())
        barrel_stripped = _strip_lean_comments_and_strings(barrel_raw)
        barrel_imps = [
            ln.strip().split()[1]
            for ln in barrel_stripped.splitlines()
            if ln.strip().startswith("import BigDescents.")
        ]
        if barrel_imps != module_order:
            violations.append(f"Barrel imports mismatch: {barrel_imps} != {module_order}")

    axioms_fp = repo_root / CHECK_AXIOMS_REL
    audited_axioms_count = 0
    if not axioms_fp.is_file():
        violations.append(f"Missing axiom audit script: {CHECK_AXIOMS_REL}")
    else:
        ax_stripped = _strip_lean_comments_and_strings(axioms_fp.read_text(encoding="utf-8"))
        audited_axioms_count = len(re.findall(r"``BigDescents\.[A-Za-z0-9_]+", ax_stripped))
        if audited_axioms_count != EXPECTED_AUDITED_AXIOMS_COUNT:
            violations.append(
                f"Unexpected audited theorem count in {CHECK_AXIOMS_REL}: "
                f"{audited_axioms_count} != {EXPECTED_AUDITED_AXIOMS_COUNT}"
            )

    manifest_fp = repo_root / LAKE_MANIFEST_REL
    manifest_info: dict[str, Any] = {}
    if not manifest_fp.is_file():
        violations.append(f"Missing manifest: {LAKE_MANIFEST_REL}")
    else:
        m_data = json.loads(manifest_fp.read_text(encoding="utf-8"))
        if m_data.get("name") != "big_descents":
            violations.append(f"Unexpected lake-manifest package name: {m_data.get('name')!r}")
        mathlib_pkg = next(
            (pkg for pkg in m_data.get("packages", []) if pkg.get("name") == "mathlib"), None
        )
        if not isinstance(mathlib_pkg, dict):
            violations.append("Missing mathlib package entry in lake-manifest.json")
        else:
            rev = mathlib_pkg.get("rev")
            in_rev = mathlib_pkg.get("inputRev")
            if rev != EXPECTED_MATHLIB_REV:
                violations.append(f"Unexpected mathlib rev: {rev!r} != {EXPECTED_MATHLIB_REV!r}")
            if in_rev != "v4.36.0":
                violations.append(f"Unexpected mathlib inputRev: {in_rev!r} != 'v4.36.0'")
            manifest_info = {"rev": rev, "inputRev": in_rev}

    return {
        "passed": len(violations) == 0,
        "max_abs_error": "0",
        "acyclic_module_count": len(per_file),
        "module_count": len(per_file) + (1 if barrel_fp.is_file() else 0),
        "acyclic_total_lines": total_lines,
        "barrel_lines": barrel_lines_count,
        "total_lines": total_lines + barrel_lines_count,
        "total_bare_src_thms": total_bare,
        "total_attr_src_thms": total_attr,
        "total_kernel_theorems": sum(s["kernel_theorems"] for s in LEAN_MODULE_SPECS.values()),
        "total_kernel_declarations": sum(s["kernel_declarations"] for s in LEAN_MODULE_SPECS.values()),
        "audited_axioms_count": audited_axioms_count,
        "statement_module_purity": statement_purity,
        "per_file": per_file,
        "mathlib_manifest": manifest_info,
        "violations": violations,
    }


def run_all_repro_checks(repo_root: Path = REPO_ROOT) -> dict[str, Any]:
    """Execute all 9 exact 0-error mathematical checks plus the static Lean repository audit."""
    t0 = time.perf_counter()
    c1 = check_01_revcomp_and_small_enum()
    c2 = check_02_finite_brackets_3_59_from_lean(repo_root=repo_root)
    c3 = check_03_b132_rationalization_and_ferrari_identities()
    c4 = check_04_b132_tail_radical_sandwiches()
    c5 = check_05_b132_two_range_antitone_closure()
    c6 = check_06_b231_321_bernstein_and_cubic_identities()
    c7 = check_07_b213_231_and_b123_favard_identities()
    c8 = check_08_b7_excluded_shifted_vieta_witness()
    c9 = check_09_erdos_szekeres_and_gen123_132()
    c10 = audit_lean_sources_static(repo_root=repo_root)

    math_checks = (c1, c2, c3, c4, c5, c6, c7, c8, c9)
    math_checks_passed = sum(1 for c in math_checks if c.get("passed") is True)
    results: dict[str, Any] = {
        "check_01_revcomp_and_small_enum": c1,
        "check_02_finite_brackets_3_59_from_lean": c2,
        "check_03_b132_rationalization_and_ferrari_identities": c3,
        "check_04_b132_tail_radical_sandwiches": c4,
        "check_05_b132_two_range_antitone_closure": c5,
        "check_06_b231_321_bernstein_and_cubic_identities": c6,
        "check_07_b213_231_and_b123_favard_identities": c7,
        "check_08_b7_excluded_shifted_vieta_witness": c8,
        "check_09_erdos_szekeres_and_gen123_132": c9,
        "lean_static_audit": c10,
    }
    elapsed = round(time.perf_counter() - t0, 3)
    return {
        "passed": all(r["passed"] for r in results.values()),
        "max_abs_error": "0",
        "math_checks_passed": math_checks_passed,
        "wall_time_sec": elapsed,
        "scope": PRIMARY_SOURCE_SCOPE,
        "checks": results,
    }


if __name__ == "__main__":
    report = run_all_repro_checks()
    print(json.dumps(report, indent=2))
    raise SystemExit(0 if report["passed"] else 1)
