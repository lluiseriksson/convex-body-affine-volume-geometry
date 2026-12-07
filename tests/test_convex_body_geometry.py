"""Pytest suite for exact zero-float verification of Theorems 2.1 through 6.1."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

import verify_convex_body_geometry as vcbg


def test_zero_float_ast_audit() -> None:
    assert vcbg.audit_zero_float_ast(ROOT / "scripts" / "verify_convex_body_geometry.py")
    assert vcbg.audit_zero_float_ast(Path(__file__))


def test_theorem_2_1_john_frame_containment_and_welch() -> None:
    res = vcbg.verify_theorem_2_1()
    assert res["simplex3_off_gram"] == "3/4"
    assert res["quad_S2"] == "3298/3249"
    assert res["quad_weighted_ceil"] == "-1649/4849"
    assert res["pyramid_c0"] == "3/4"


def test_theorem_3_1_mahler_lp_log_concavity_and_stability() -> None:
    res = vcbg.verify_theorem_3_1()
    assert res["c2_plus_C2"] == "5"


def test_theorem_4_1_rogers_shephard_iterated_pyramid_band() -> None:
    res = vcbg.verify_theorem_4_1()
    assert res["R_4_1"] == "30"
    assert res["R_4_2"] == "50"
    assert res["R_4_3"] == "70"
    assert res["R_6_3"] == "420"


def test_theorem_5_1_loomis_whitney_and_ellipsoidal_szasz() -> None:
    res = vcbg.verify_theorem_5_1()
    assert res["det_B3"] == "36"
    assert res["prod_diag_B3"] == "67628/729"
    assert res["prod_2x2_B3"] == "2736448/729"
    assert res["L32_B1_sq"] == "2/9"


def test_theorem_6_1_ellipsoid_duality_isotropic_and_cube_sections() -> None:
    res = vcbg.verify_theorem_6_1()
    assert res["ellipsoid_eta3_floor"] == "3/5"
    assert res["ellipsoid_gen_prod"] == "1334/729"
    assert res["S4_exact"] == "4/3"
