#!/usr/bin/env python3
"""Check the axiom report of the janson-chaos package.

    lake env lean Axioms.lean | python3 check_axioms.py

Reads the output of `Axioms.lean` on standard input (or from the file given as the only argument) and exits with an
error unless there is a report for every `#print axioms` line of `Axioms.lean`, and every reported theorem depends
only on Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound`. Standard library only.
"""
import json
import pathlib
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED = set(json.loads((HERE / "comparator.json").read_text())["theorem_names"]) | {
    "Chaos.janson_moments",
    "Chaos.janson_moments_of_ornsteinUhlenbeck",
    "Chaos.isRealChaos_iff_ornsteinUhlenbeck",
    "Chaos.real_moment_compare",
    "Chaos.real_moment_compare_strict",
    "Chaos.real_moment_eq_iff",
    "Chaos.real_squared_excess",
    "Chaos.real_squared_excess_strict",
    "Chaos.realWick_moment_compare",
    "Chaos.real_sharp",
    "Chaos.vector_moment_compare",
    "Chaos.vector_moment_isotropic",
    "Chaos.gaussian_moment_trace",
    "Chaos.vector_moment_trace",
    "Chaos.pair_moment_compare",
    "Chaos.complexWick_moment_compare",
    "Chaos.Core.moment_compare_L2",
    "Chaos.Core.moment_compare_countable",
    "Chaos.Core.moment_compare_countable_strict_of_l1",
    "Chaos.Core.squared_excess_L2",
    "Chaos.Core.squared_excess_countable",
    "Chaos.Core.even_moment_countable",
    "Chaos.Core.integrable_abs_rpow_countable",
    "Chaos.Core.WienerChaos.even_moment_le",
    "Chaos.Core.janson_countable",
    "Chaos.Core.janson_L2",
    "Chaos.Core.janson_L2_integral",
    "Chaos.janson",
    "Chaos.density_endpoint",
    "Chaos.density_endpoint_integrable",
    "Chaos.density_sphere",
    "Chaos.density_sphere_integrable",
    "Chaos.continuous_sphereSide",
    "Chaos.sphereSide_zero",
    "Chaos.tendsto_gap_div",
    "Chaos.real_l1_le",
    "Chaos.real_l1_lt",
    "Chaos.real_l1_eq_iff",
    "Chaos.pair_l1_le",
    "Chaos.pair_l1_lt",
    "Chaos.realWick_l1_le",
    "Chaos.realWick_l1_lt",
    "Chaos.complexWick_l1_le",
    "Chaos.complexWick_l1_lt",
    "Chaos.wickPolynomial_mem",
    "Chaos.complexWickPolynomial_mem",
    "Chaos.evalPair_createComplex",
    "Chaos.Core.mem_wienerChaos_iff_chaos",
    "Chaos.Core.exists_polynomial_of_mem_wienerChaos",
    "Chaos.Core.WienerChaos.toLp_mem_wienerChaos",
    "Chaos.Core.wienerChaos_orthogonal",
    "Chaos.Core.janson",
    "Chaos.Core.WienerChaos.l1_le",
    "Chaos.Core.WienerChaos.l1_lt",
    "Chaos.Core.WienerChaos.l1_eq_iff",
    "Chaos.Core.WienerChaos.pair_l1_le",
    "Chaos.Core.WienerChaos.pair_l1_lt",
    "Chaos.elliptic_inner_eq",
    "Chaos.elliptic_norm_sq_eq",
    "Chaos.real_polarized_phase",
    "Chaos.real_polarized_excess",
    "Chaos.real_polarized_excess_of_deriv3",
    "Chaos.real_polarized_excess_even",
    "Chaos.integral_norm_stdComplexCoord_rpow",
    "Chaos.pair_moment_compare_gamma",
    "Chaos.complexWick_moment_compare_gamma",
    "Chaos.complexWick_sharp",
    "Chaos.real_l1_countable",
    "Chaos.real_l1_lt_countable",
    "Chaos.real_squared_excess_countable",
    "Chaos.real_squared_excess_strict_countable",
    "Chaos.real_squared_excess_eq_iff_countable",
    "Chaos.real_moment_compare_countable",
    "Chaos.real_moment_compare_strict_countable",
    "Chaos.janson_moments_countable",
    "Chaos.projection_variance_countable_eq",
    "Chaos.covariance_countable_posSemidef",
    "Chaos.vector_moment_compare_countable",
    "Chaos.vector_moment_trace_countable",
    "Chaos.vector_moment_isotropic_countable",
    "Chaos.pair_moment_compare_countable",
    "Chaos.pair_moment_compare_countable_gamma",
    "Chaos.pair_l1_countable",
    "Chaos.Core.countableChaosSubmodule_eq_hermiteClosure",
    "Chaos.Core.janson_countable_strict",
    "Chaos.Core.janson_countable_eq_iff",
    "Chaos.Core.squared_excess_countable_strict",
    "Chaos.Core.squared_excess_countable_eq_iff",
    "Chaos.Core.moment_compare_countable_strict",
    "Chaos.Core.moment_compare_countable_eq_iff",
}


def parse(text):
    """Map each reported theorem to the set of its axioms."""
    flat = " ".join(text.split())
    reports = {}
    for name, body in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", flat):
        reports[name] = {a.strip() for a in body.split(",") if a.strip()}
    for name in re.findall(r"'([^']+)' does not depend on any axioms", flat):
        reports[name] = set()
    return reports


def main():
    if len(sys.argv) > 2:
        sys.exit(__doc__)
    text = pathlib.Path(sys.argv[1]).read_text() if len(sys.argv) == 2 else sys.stdin.read()
    reports = parse(text)
    requested = re.findall(r"^#print axioms (\S+)", (HERE / "Axioms.lean").read_text(), re.M)
    errors = []
    for name in sorted(REQUIRED.difference(requested)):
        errors.append(f"Axioms.lean omits required theorem {name}")
    for name in requested:
        if name not in reports:
            errors.append(f"no axiom report for {name}")
    for name in reports:
        if name not in requested:
            errors.append(f"report for {name}, which Axioms.lean does not request")
    for name, axioms in sorted(reports.items()):
        extra = sorted(axioms - STANDARD)
        if extra:
            errors.append(f"{name} depends on axioms outside propext, Classical.choice, Quot.sound: {', '.join(extra)}")
    for name in requested:
        if name in reports:
            print(f"{name}: {', '.join(sorted(reports[name])) or 'no axioms'}")
    if errors:
        print("\n".join(errors), file=sys.stderr)
        sys.exit(1)
    print(f"OK: {len(requested)} theorems, standard axioms only")


if __name__ == "__main__":
    main()
