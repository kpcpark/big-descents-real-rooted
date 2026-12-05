"""Standalone exact verification runner for BigDescents.

Executes all 9 deterministic exact-arithmetic mathematical checks plus the static Lean 4.36.0 /
BigDescentStatement.lean purity audit in `verify/repro_engine.py` (pure Python 3.10+ standard
library only; zero floating-point assertions; `max_abs_error == "0"`), exiting non-zero on failure.
"""

from __future__ import annotations

import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

import repro_engine as re_mod


def main() -> int:
    summary = re_mod.run_all_repro_checks()
    checks = summary["checks"]
    c1 = checks["check_01_revcomp_and_small_enum"]
    c2 = checks["check_02_finite_brackets_3_59_from_lean"]
    c5 = checks["check_05_b132_two_range_antitone_closure"]
    c6 = checks["check_06_b231_321_bernstein_and_cubic_identities"]
    c8 = checks["check_08_b7_excluded_shifted_vieta_witness"]
    c10 = checks["lean_static_audit"]
    print(
        json.dumps(
            {
                "passed": summary["passed"],
                "max_abs_error": summary["max_abs_error"],
                "wall_time_sec": summary["wall_time_sec"],
                "math_checks_passed": summary["math_checks_passed"],
                "check_passed": {k: v["passed"] for k, v in checks.items()},
                "counts": {
                    "revcomp_perms_checked_n_0_to_6": c1["revcomp_perms_checked_n_0_to_6"],
                    "finite_bracket_lists_3_59": c2["lists_verified"],
                    "finite_brackets_total": c2["total_brackets"],
                    "finite_brackets_max_p": c2["max_p"],
                    "finite_brackets_max_q": c2["max_q"],
                    "cbox_full_parity_M1_M4_R": c5["cbox_full_parity_M1_M4_R"],
                    "La_60_74_cap_sum_sq": c5["La_60_74_cap_sum_sq"],
                    "La_75_inf_cap_sum_sq": c5["La_75_inf_cap_sum_sq"],
                    "bernstein_coefficients": c6["bernstein_coefficients"],
                    "b7_shifted_vieta_e2": c8["shifted_vieta_e2"],
                    "standalone_lean_files": c10["module_count"],
                    "standalone_lean_acyclic_modules": c10["acyclic_module_count"],
                    "standalone_lean_total_lines": c10["total_lines"],
                    "standalone_lean_acyclic_lines": c10["acyclic_total_lines"],
                    "standalone_lean_bare_src_thms": c10["total_bare_src_thms"],
                    "standalone_lean_attr_src_thms": c10["total_attr_src_thms"],
                    "standalone_lean_kernel_theorems": c10["total_kernel_theorems"],
                    "standalone_lean_kernel_declarations": c10["total_kernel_declarations"],
                    "audited_axioms_count": c10["audited_axioms_count"],
                    "statement_module_lines": c10["statement_module_purity"]["lines"],
                    "statement_module_zero_proofs": c10["statement_module_purity"]["zero_proofs"],
                },
            },
            indent=2,
        )
    )
    return 0 if (summary["passed"] and summary["max_abs_error"] == "0") else 1


if __name__ == "__main__":
    raise SystemExit(main())
