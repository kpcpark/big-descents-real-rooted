"""Standalone pytest verification suite for BigDescents (pure Python stdlib engine)."""

from __future__ import annotations

import ast
import json
from pathlib import Path
import sys

VERIFY_DIR = Path(__file__).resolve().parent
if str(VERIFY_DIR) not in sys.path:
    sys.path.insert(0, str(VERIFY_DIR))

import repro_engine as re_mod

ALLOWED_ENGINE_IMPORTS = frozenset(
    {
        "__future__",
        "fractions",
        "itertools",
        "json",
        "math",
        "pathlib",
        "re",
        "time",
        "typing",
    }
)


def _collect_import_roots(py_path: Path) -> set[str]:
    tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
    roots: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                roots.add(alias.name.split(".")[0])
        elif isinstance(node, ast.ImportFrom):
            if node.level == 0 and node.module:
                roots.add(node.module.split(".")[0])
    return roots


def test_01_pure_stdlib_imports_and_zero_unused_locals() -> None:
    engine_path = VERIFY_DIR / "repro_engine.py"
    assert engine_path.is_file()
    roots = _collect_import_roots(engine_path)
    assert roots.issubset(ALLOWED_ENGINE_IMPORTS), roots - ALLOWED_ENGINE_IMPORTS

    tree = ast.parse(engine_path.read_text(encoding="utf-8"), filename=str(engine_path))
    imported_names: set[str] = set()
    for node in tree.body:
        if isinstance(node, ast.Import):
            for alias in node.names:
                imported_names.add(alias.asname or alias.name.split(".")[0])
        elif isinstance(node, ast.ImportFrom) and node.module != "__future__":
            for alias in node.names:
                imported_names.add(alias.asname or alias.name)
    all_loaded = {
        sub.id
        for sub in ast.walk(tree)
        if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load)
    }
    assert sorted(imported_names - all_loaded) == []

    for node in ast.walk(tree):
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            stored = {
                sub.id
                for sub in ast.walk(node)
                if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Store)
            }
            loaded = {
                sub.id
                for sub in ast.walk(node)
                if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load)
            }
            unused = sorted(name for name in stored - loaded if not name.startswith("_"))
            assert unused == [], f"Unused locals in {node.name}: {unused}"


def test_02_primary_source_scope_and_constants() -> None:
    scope = re_mod.PRIMARY_SOURCE_SCOPE
    assert "2408.15111v2" in scope["primary_paper"]
    assert "10.1007/s00026-026-00805-1" in scope["primary_paper"]
    for author in ("Sergi Elizalde", "Johnny Rivera Jr.", "Yan Zhuang"):
        assert author in scope["authors"]
    assert "Alexandersson" in scope["catalog_anchor"]
    assert "Wag92" in scope["catalog_anchor"]
    prior_joined = " ".join(scope["attributed_prior_art_and_companions"])
    assert "Theorem 4.5" in prior_joined and "{231}" in prior_joined
    assert "Per Alexandersson" in prior_joined and "{321}" in prior_joined
    bridges_joined = " ".join(scope["published_external_bridges"])
    for ref in ("Theorem 2.13", "Theorem 3.3", "Theorem 3.8"):
        assert ref in bridges_joined
    assert len(scope["resolved_novel_claims"]) == 4
    assert len(scope["open_boundaries"]) == 4
    assert len(re_mod.PATTERNS_S3) == 6
    assert len(re_mod.LEAN_MODULE_SPECS) == 15


def test_03_revcomp_enumeration_and_erdos_szekeres() -> None:
    c1 = re_mod.check_01_revcomp_and_small_enum()
    assert c1["passed"] is True
    assert c1["max_abs_error"] == "0"
    assert c1["revcomp_perms_checked_n_0_to_6"] == 874
    assert c1["b7_123_132_coeffs"] == [2, 14, 31, 16, 1]
    assert c1["b4_123_321_coeffs"] == [1, 2, 1]

    c9 = re_mod.check_09_erdos_szekeres_and_gen123_132()
    assert c9["passed"] is True
    assert c9["max_abs_error"] == "0"
    assert c9["gen123_132_size_at_7"] == 64
    assert c9["erdos_szekeres_s5_verified"] == 120


def test_04_finite_brackets_3_59_pure_nat_and_fraction() -> None:
    c2 = re_mod.check_02_finite_brackets_3_59_from_lean()
    assert c2["passed"] is True
    assert c2["max_abs_error"] == "0"
    assert c2["lists_verified"] == 57
    assert c2["total_brackets"] == 2_223
    assert c2["max_p"] == 3_707
    assert c2["max_p_bits"] == 12
    assert c2["max_q"] == 6_356
    assert c2["max_q_bits"] == 13


def test_05_ferrari_identities_and_tail_radical_sandwiches() -> None:
    c3 = re_mod.check_03_b132_rationalization_and_ferrari_identities()
    assert c3["passed"] is True
    assert c3["max_abs_error"] == "0"
    assert len(c3["identities_verified"]) == 4

    c4 = re_mod.check_04_b132_tail_radical_sandwiches()
    assert c4["passed"] is True
    assert c4["max_abs_error"] == "0"
    assert c4["sandwiches_verified"] == ["S1_upper", "S1_lower", "S4_upper", "S4_lower"]


def test_06_two_range_antitone_closure_and_cbox_parity() -> None:
    c5 = re_mod.check_05_b132_two_range_antitone_closure()
    assert c5["passed"] is True
    assert c5["max_abs_error"] == "0"
    assert c5["cbox_full_parity_M1_M4_R"] is True
    assert c5["La_60_74_eB2_plus_eD2_exact_lt_1"] == "True"
    assert c5["La_60_74_cap_sum_sq"] == "986029/1000000"
    assert c5["La_75_inf_cap_sum_sq"] == "9601/10000"
    assert c5["Lb_cap_sum_sq"] == "5573/10000"
    assert c5["ML_cap_sum_sq"] == "1417/2500"
    assert c5["R_cap_sum_sq"] == "89/400"


def test_07_b231_321_bernstein_companions_and_b7_shifted_vieta() -> None:
    c6 = re_mod.check_06_b231_321_bernstein_and_cubic_identities()
    assert c6["passed"] is True
    assert c6["max_abs_error"] == "0"
    assert c6["bernstein_coefficients"] == [13, 283, 267, 88, 10]

    c7 = re_mod.check_07_b213_231_and_b123_favard_identities()
    assert c7["passed"] is True
    assert c7["max_abs_error"] == "0"
    assert c7["b123_symbolic_bivariate_identity"] is True

    c8 = re_mod.check_08_b7_excluded_shifted_vieta_witness()
    assert c8["passed"] is True
    assert c8["max_abs_error"] == "0"
    assert c8["b7_coeffs"] == [2, 14, 31, 16, 1]
    assert c8["b7_shifted_at_neg1_minus_x"] == [4, 4, -11, -12, 1]
    assert c8["shifted_vieta_e2"] == -11
    assert c8["rolle_b7_prime_neg1"] == -4
    assert c8["rolle_b7_prime_0"] == 14


def test_08_lean_static_audit_and_full_runner_json() -> None:
    lean = re_mod.audit_lean_sources_static()
    assert lean["passed"] is True, lean["violations"]
    assert lean["acyclic_module_count"] == 15
    assert lean["module_count"] == 16
    assert lean["acyclic_total_lines"] == 21_654
    assert lean["total_bare_src_thms"] == 663
    assert lean["total_attr_src_thms"] == 663
    assert lean["total_kernel_theorems"] == 677
    assert lean["total_kernel_declarations"] == 3_183
    assert lean["audited_axioms_count"] == 89

    stmt = lean["statement_module_purity"]
    assert stmt["lines"] == 288
    assert stmt["mathlib_only_imports"] is True
    assert stmt["forbidden_statement_tokens"] == []
    assert stmt["has_prop_specs"] is True
    assert stmt["zero_proofs"] is True

    assert lean["mathlib_manifest"]["rev"] == re_mod.EXPECTED_MATHLIB_REV
    assert lean["mathlib_manifest"]["inputRev"] == "v4.36.0"

    summary = re_mod.run_all_repro_checks()
    assert summary["passed"] is True
    assert summary["max_abs_error"] == "0"
    assert summary["math_checks_passed"] == 9
    assert len(summary["checks"]) == 10
    decoded = json.loads(json.dumps(summary))
    assert decoded["passed"] is True
