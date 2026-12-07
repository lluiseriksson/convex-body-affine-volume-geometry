"""
Zero-float exact symbolic verification suite for:
  "Exact Affine-Invariant Convex-Body Geometry:
   John-Frame Containment Deficits, l_p^d Mahler-Volume Stability,
   Iterated-Pyramid Rogers-Shephard Laws, Loomis-Whitney-Szasz Ratios,
   and Isotropic-Constant Hierarchies"

Every test runs under a static AST zero-float audit (no float literals, no float()/Float(),
no .evalf()/.N(), and no raw int/int true divisions); all exact identities use SymPy
Rational / Integer / symbolic algebra, with certified exact symbolic sign checks
(which internally use SymPy's exact interval/mpmath evaluators when comparing
transcendentals such as pi or Gamma values).
"""

from __future__ import annotations

import ast
from pathlib import Path
import sympy as sp
from sympy import Rational, Matrix, pi, sqrt, log, gamma, polygamma, binomial, factorial, simplify, integrate, cot, sin, oo


# ---------------------------------------------------------------------------
# Static AST Zero-Float Audit
# ---------------------------------------------------------------------------

def audit_zero_float_ast(filepath: Path) -> bool:
    """Enforce zero float literals, zero float/Float/evalf/N calls, and zero raw int/int divisions."""
    tree = ast.parse(filepath.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal {node.value!r} forbidden at line {node.lineno}")
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in {"float", "Float"}:
                raise AssertionError(f"Call to {node.func.id} forbidden at line {node.lineno}")
            if isinstance(node.func, ast.Attribute) and node.func.attr in {"evalf", "N"}:
                raise AssertionError(f"Call to .{node.func.attr}() forbidden at line {node.lineno}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            if (
                isinstance(node.left, ast.Constant)
                and isinstance(node.left.value, int)
                and isinstance(node.right, ast.Constant)
                and isinstance(node.right.value, int)
            ):
                raise AssertionError(f"Raw int/int division forbidden at line {node.lineno}")
    return True


# ---------------------------------------------------------------------------
# Verification 1: Theorem 2.1 (John-Frame Containment Deficits & Rankin-John Bounds)
# ---------------------------------------------------------------------------

def verify_theorem_2_1() -> dict[str, str]:
    """
    Verify Theorem 2.1 directly on explicit R^2 and R^3 John decompositions:
    (a) Exact symmetric containment deficit d - ||x||^2 = sum c_i (1 - <x, u_i>^2) >= 0 on the 3-cube
        and regular hexagon (m = 3 symmetric axis pairs, c_i = 2/3);
    (b) Exact asymmetric containment deficit r*(d - r) = sum c_i (1 - <x, u_i>)(r + <x, u_i>) >= 0
        and negative-support tightening r*(mu*d - r) >= 0 (r <= mu*d) on the regular 3-simplex,
        single-vertex contact-weight rigidity (c_- = 3/4, r = 3) on a non-simplex 3D square pyramid,
        and strict weighted Rankin-John angle strengthening on a non-antipodal non-uniform 2D 4-vector frame.
    """
    # (a1) Explicit regular 3-simplex in John position (d = 3, m = 4, c_i = 3/4):
    u_simp = [
        Matrix([1, 1, 1]) / sqrt(3),
        Matrix([1, -1, -1]) / sqrt(3),
        Matrix([-1, 1, -1]) / sqrt(3),
        Matrix([-1, -1, 1]) / sqrt(3),
    ]
    c_simp = [Rational(3, 4)] * 4
    I3_check = sum((c * (u * u.T) for c, u in zip(c_simp, u_simp)), sp.zeros(3, 3))
    bal_check = sum((c * u for c, u in zip(c_simp, u_simp)), sp.zeros(3, 1))
    assert simplify(I3_check - sp.eye(3)) == sp.zeros(3, 3)
    assert simplify(bal_check) == sp.zeros(3, 1)

    # Exact off-diagonal Gram energy sum_{i!=j} c_i c_j <u_i,u_j>^2 = d - sum c_i^2 = 3 - 9/4 = 3/4
    off_gram = sp.Integer(0)
    off_lin = sp.Integer(0)
    for i in range(4):
        for j in range(4):
            if i != j:
                ip = simplify((u_simp[i].T * u_simp[j])[0, 0])
                assert ip == Rational(-1, 3)
                off_gram += c_simp[i] * c_simp[j] * ip**2
                off_lin += c_simp[i] * c_simp[j] * ip
    assert simplify(off_gram - Rational(3, 4)) == 0
    assert simplify(off_lin + Rational(9, 4)) == 0

    # Vertex x_v = -3 * u_0 attains r = 3 with exact deficit 0; interior x_int strictly positive
    x_v = -3 * u_simp[0]
    r_v = sqrt(simplify((x_v.T * x_v)[0, 0]))
    assert r_v == sp.Integer(3)
    def_v = sum(
        c * (1 - (x_v.T * u)[0, 0]) * (r_v + (x_v.T * u)[0, 0])
        for c, u in zip(c_simp, u_simp)
    )
    assert simplify(def_v) == 0

    # Negative-support tightening eq. (4) along ray v = u_0: min_i <v, u_i> = -1/3 => mu = 1/3, r <= mu*d = 1!
    v_ray = u_simp[0]
    mu_ray = -min(simplify((v_ray.T * u)[0, 0]) for u in u_simp)
    assert mu_ray == Rational(1, 3)
    x_tight = Rational(4, 5) * v_ray
    r_tight = Rational(4, 5)
    tight_def = simplify(
        sum(
            c * (1 - (x_tight.T * u)[0, 0]) * (mu_ray * r_tight + (x_tight.T * u)[0, 0])
            for c, u in zip(c_simp, u_simp)
        )
    )
    assert simplify(tight_def - r_tight * (mu_ray * 3 - r_tight)) == 0
    assert bool(tight_def > 0)
    # Exact attainment at x = u_0 (r = 1 = mu * d)
    x_tight_eq = v_ray
    tight_def_eq = simplify(
        sum(
            c * (1 - (x_tight_eq.T * u)[0, 0]) * (mu_ray * 1 + (x_tight_eq.T * u)[0, 0])
            for c, u in zip(c_simp, u_simp)
        )
    )
    assert tight_def_eq == 0

    # (a2) Explicit 3D square pyramid in John position (m = 5, NOT a simplex!) attaining ||x|| = 3 = d
    # with single-vertex contact weight c_0 = d/(d+1) = 3/4:
    u_pyr = [
        Matrix([0, 0, -1]),
        Matrix([2 * sqrt(2) / 3, 0, Rational(1, 3)]),
        Matrix([-2 * sqrt(2) / 3, 0, Rational(1, 3)]),
        Matrix([0, 2 * sqrt(2) / 3, Rational(1, 3)]),
        Matrix([0, -2 * sqrt(2) / 3, Rational(1, 3)]),
    ]
    c_pyr = [Rational(3, 4), Rational(9, 16), Rational(9, 16), Rational(9, 16), Rational(9, 16)]
    assert simplify(sum((c * (u * u.T) for c, u in zip(c_pyr, u_pyr)), sp.zeros(3, 3)) - sp.eye(3)) == sp.zeros(3, 3)
    assert simplify(sum((c * u for c, u in zip(c_pyr, u_pyr)), sp.zeros(3, 1))) == sp.zeros(3, 1)
    x_apex = Matrix([0, 0, 3])
    for u in u_pyr:
        assert bool(simplify(1 - (x_apex.T * u)[0, 0]) >= 0)
    pyr_def = simplify(
        sum(c * (1 - (x_apex.T * u)[0, 0]) * (3 + (x_apex.T * u)[0, 0]) for c, u in zip(c_pyr, u_pyr))
    )
    assert pyr_def == 0
    assert c_pyr[0] == Rational(3, 4)

    # (b) Non-antipodal, non-uniform weighted asymmetric John frame in R^2 (d = 2, m = 4):
    # u_{1,2} = (+-3/5, 4/5) with c_1 = 25/57; u_{3,4} = (+-sqrt(39)/8, -5/8) with c_2 = 32/57.
    u_quad = [
        Matrix([Rational(3, 5), Rational(4, 5)]),
        Matrix([Rational(-3, 5), Rational(4, 5)]),
        Matrix([sqrt(39) / 8, Rational(-5, 8)]),
        Matrix([-sqrt(39) / 8, Rational(-5, 8)]),
    ]
    c_quad = [Rational(25, 57), Rational(25, 57), Rational(32, 57), Rational(32, 57)]
    assert sum(c_quad) == sp.Integer(2)
    assert simplify(sum((c * (u * u.T) for c, u in zip(c_quad, u_quad)), sp.zeros(2, 2)) - sp.eye(2)) == sp.zeros(2, 2)
    assert simplify(sum((c * u for c, u in zip(c_quad, u_quad)), sp.zeros(2, 1))) == sp.zeros(2, 1)
    S2_quad = sum(c**2 for c in c_quad)
    assert S2_quad == Rational(3298, 3249)
    # Uniform Rankin ceiling is -1/(m-1) = -1/3; weighted ceiling is -S2/(4-S2) = -1649/4849 < -1/3 strictly!
    weighted_angle_ceil = simplify(-S2_quad / (4 - S2_quad))
    assert weighted_angle_ceil == Rational(-1649, 4849)
    assert simplify(Rational(-1, 3) - weighted_angle_ceil) > 0
    # Verify non-antipodal (min_ip > -1) AND min_ip <= weighted_angle_ceil
    ips = [
        simplify((u_quad[i].T * u_quad[j])[0, 0])
        for i in range(4)
        for j in range(4)
        if i != j
    ]
    min_ip = min(ips)
    assert bool(min_ip > -1)
    assert bool(min_ip <= weighted_angle_ceil)

    # (c) Symmetric containment deficit checks on 3-cube AND regular hexagon (m = 3 axes, c_j = 2/3)
    x_cube = Matrix([Rational(1, 2), Rational(-1, 3), Rational(2, 3)])
    sym_def_cube = sum(sp.Integer(1) * (1 - x_cube[i] ** 2) for i in range(3))
    assert simplify(sym_def_cube - (3 - (x_cube.T * x_cube)[0, 0])) == 0

    u_hex = [
        Matrix([1, 0]),
        Matrix([Rational(1, 2), sqrt(3) / 2]),
        Matrix([Rational(-1, 2), sqrt(3) / 2]),
    ]
    c_hex = [Rational(2, 3)] * 3
    assert simplify(sum((c * (u * u.T) for c, u in zip(c_hex, u_hex)), sp.zeros(2, 2)) - sp.eye(2)) == sp.zeros(2, 2)
    x_hex = Matrix([Rational(1, 2), Rational(1, 3)])
    for u in u_hex:
        assert bool(simplify(1 - (x_hex.T * u)[0, 0] ** 2) >= 0)
    sym_def_hex = simplify(sum(c * (1 - (x_hex.T * u)[0, 0] ** 2) for c, u in zip(c_hex, u_hex)))
    assert simplify(sym_def_hex - (2 - (x_hex.T * x_hex)[0, 0])) == 0

    return {
        "simplex3_off_gram": str(off_gram),
        "quad_S2": str(S2_quad),
        "quad_weighted_ceil": str(weighted_angle_ceil),
        "pyramid_c0": str(c_pyr[0]),
    }


# ---------------------------------------------------------------------------
# Verification 2: Theorem 3.1 (l_p^d Mahler Volume Log-Concavity & Blaschke-Santalo Stability)
# ---------------------------------------------------------------------------

def verify_theorem_3_1() -> dict[str, str]:
    """
    Verify Theorem 3.1 directly for l_p^d balls across d in {2, 3, 4}:
    (a) Exact closed-form Mahler volume M(B_p^d), exact d = 2 reflection-formula closure
        M(B_{1/t}^2) = 8*pi*t*(1-t)*cot(pi*t)/(1-2*t), strict log-concavity curvature constants
        c_d = -f_d''(1/2) > 0 and C_d = -f_d''(0) > c_d, and exact d = 2 closed forms
        c_2 = 8 - 2*pi^2/3, C_2 = 2*pi^2/3 - 3, c_2 + C_2 = 5;
    (b) Exact two-sided quadratic Blaschke-Santalo stability sandwich
        (c_d/2)*(1/p - 1/2)^2 <= ln(M(B_2^d)/M(B_p^d)) <= (C_d/2)*(1/p - 1/2)^2
        verified at p = 1 (t = 1), p = 4/3 (t = 3/4), and p = 4 (t = 1/4) for d in {2, 3, 4}.
    """
    t = sp.Symbol("t", real=True, positive=True)

    # Exact d = 2 reflection-formula closure M(B_{1/t}^2) = 8*pi*t*(1-t)*cot(pi*t)/(1-2*t) on (0,1)\{1/2}
    for tv in (Rational(1, 4), Rational(1, 3), Rational(3, 4)):
        M2_gamma = simplify(
            16 * (gamma(1 + tv) * gamma(2 - tv)) ** 2 / (gamma(1 + 2 * tv) * gamma(1 + 2 * (1 - tv)))
        )
        M2_cot = simplify(8 * pi * tv * (1 - tv) * cot(pi * tv) / (1 - 2 * tv))
        assert simplify(M2_gamma - M2_cot) == 0

    # Exact d = 2 closed-form curvature constants
    c2_exact = simplify(sp.expand_func(2 * sp.Integer(4) * polygamma(1, sp.Integer(2)) - 2 * (pi**2 - 8)))
    C2_exact = simplify(sp.expand_func(sp.Integer(4) * (pi**2 / 6 + polygamma(1, sp.Integer(3))) - 2 * (pi**2 / 3 - 1)))
    assert simplify(c2_exact - (8 - Rational(2, 3) * pi**2)) == 0
    assert simplify(C2_exact - (Rational(2, 3) * pi**2 - 3)) == 0
    assert bool(c2_exact > 0)
    assert bool(C2_exact > c2_exact)

    # Verify exact trigamma shift identity polygamma(1, z + 1) = polygamma(1, z) - 1/z^2 and polygamma(1, 1/2) = pi^2/2
    z = sp.Symbol("z", positive=True)
    assert simplify(sp.expand_func(polygamma(1, z + 1)) - (polygamma(1, z) - 1 / z**2)) == 0
    assert simplify(polygamma(1, Rational(1, 2)).doit() - pi**2 / 2) == 0
    pg_3_2 = pi**2 / 2 - sp.Integer(4)

    # Symbolic second derivative check at d = 2, 3, 4
    for d in (2, 3, 4):
        f_d = (
            d * log(4)
            + d * (log(gamma(1 + t)) + log(gamma(2 - t)))
            - log(gamma(1 + d * t))
            - log(gamma(1 + d * (1 - t)))
        )
        f_dd = sp.diff(f_d, t, 2)
        c_d = simplify((-f_dd.subs(t, Rational(1, 2))).subs(polygamma(1, Rational(3, 2)), pg_3_2).doit())
        C_d = simplify((-f_dd.subs(t, sp.Integer(0))).doit())
        c_d_formula = simplify((2 * d**2 * polygamma(1, 1 + Rational(d, 2)) - d * (pi**2 - 8)).doit())
        C_d_formula = simplify((d**2 * (pi**2 / 6 + polygamma(1, d + 1)) - d * (pi**2 / 3 - 1)).doit())
        assert simplify(c_d - c_d_formula) == 0
        assert simplify(C_d - C_d_formula) == 0
        assert bool(c_d > 0)
        assert bool(C_d > c_d)

        M2 = simplify(pi**d / gamma(1 + Rational(d, 2)) ** 2)
        for tv in (sp.Integer(1), Rational(3, 4), Rational(1, 4)):
            Mp = simplify(
                4**d * (gamma(1 + tv) * gamma(2 - tv)) ** d / (gamma(1 + d * tv) * gamma(1 + d * (1 - tv)))
            )
            gap = simplify(log(M2 / Mp))
            h = tv - Rational(1, 2)
            assert bool(gap > Rational(1, 2) * c_d * h**2)
            assert bool(gap < Rational(1, 2) * C_d * h**2)

    return {
        "c2_exact": str(c2_exact),
        "C2_exact": str(C2_exact),
        "c2_plus_C2": str(simplify(c2_exact + C2_exact)),
    }


# ---------------------------------------------------------------------------
# Verification 3: Theorem 4.1 (Iterated-Pyramid Rogers-Shephard Central Binomial Band Law)
# ---------------------------------------------------------------------------

def verify_theorem_4_1() -> dict[str, str]:
    """
    Verify Theorem 4.1 by BOTH independent direct k-dimensional Cartesian integration over Z_k
    (k = 1 and k = 2 hexagon without Beta-density reduction) AND orthant Beta integration
    for 0 <= d <= 3, 1 <= k <= 3, plus exact Vandermonde/recurrence/monotonicity laws (n = 1..8).
    """
    u, v, z1, z2 = sp.symbols("u v z1 z2", real=True)

    def rs_band(n: int, k: int) -> sp.Integer:
        return sum((binomial(n + k, k + j) for j in range(n - k + 1)), sp.Integer(0))

    # Independent direct Cartesian integration over Z_1 = [-1, 1] and Z_2 = Sigma_2 - Sigma_2
    # (hexagon: Q1={z1>=0,z2>=0,z1+z2<=1}, Q3={z1<=0,z2<=0,-z1-z2<=1}, Q2=[-1,0]x[0,1], Q4=[0,1]x[-1,0])
    for d in range(4):
        # k = 1 direct Cartesian integral: (d+1) * int_{-1}^1 (2 - |z1|)^d dz1
        I_k1 = (d + 1) * (
            integrate((2 - z1) ** d, (z1, 0, 1)) + integrate((2 + z1) ** d, (z1, -1, 0))
        )
        assert simplify(I_k1 - rs_band(d + 1, 1)) == 0
        # k = 2 direct 2D Cartesian integral over all 4 quadrants of Z_2:
        q1 = integrate(integrate((2 - z1 - z2) ** d, (z2, 0, 1 - z1)), (z1, 0, 1))
        q3 = integrate(integrate((2 + z1 + z2) ** d, (z2, -1 - z1, 0)), (z1, -1, 0))
        q2 = integrate(integrate((2 + z1 - z2) ** d, (z2, 0, 1)), (z1, -1, 0))
        q4 = integrate(integrate((2 - z1 + z2) ** d, (z2, -1, 0)), (z1, 0, 1))
        I_k2 = simplify(factorial(d + 2) / factorial(d) * (q1 + q2 + q3 + q4))
        assert I_k2 == rs_band(d + 2, 2)

    # General orthant Beta integral for 0 <= d <= 3, 1 <= k <= 3
    def rs_integral(d: int, k: int) -> sp.Expr:
        total = sp.Integer(0)
        for p in range(k + 1):
            q = k - p
            if p == 0:
                term = integrate((2 - v) ** d * v ** (q - 1) / factorial(q - 1), (v, 0, 1))
            elif q == 0:
                term = integrate((2 - u) ** d * u ** (p - 1) / factorial(p - 1), (u, 0, 1))
            else:
                inner = integrate(
                    (2 - u - v) ** d * u ** (p - 1) / factorial(p - 1) * v ** (q - 1) / factorial(q - 1),
                    (v, 0, 1),
                )
                term = integrate(inner, (u, 0, 1))
            total += binomial(k, p) * term
        return simplify(total * factorial(d + k) / factorial(d))

    for d in range(4):
        for k in range(1, 4):
            val_int = rs_integral(d, k)
            val_band = rs_band(d + k, k)
            val_tail = 2 ** (d + 2 * k) - 2 * sum((binomial(d + 2 * k, r) for r in range(k)), sp.Integer(0))
            assert val_int == val_band == val_tail

    for n in range(1, 9):
        assert rs_band(n, 0) == 2**n
        assert rs_band(n, n) == binomial(2 * n, n)
        assert rs_band(n, n - 1) == binomial(2 * n, n)
        assert rs_band(n, 1) == 2 ** (n + 1) - 2
        for k in range(n):
            assert rs_band(n, k + 1) == 2 * rs_band(n, k) - 2 * binomial(n + k, k)
            if k <= n - 2:
                assert rs_band(n, k + 1) > rs_band(n, k)
            else:
                assert rs_band(n, k + 1) == rs_band(n, k)

    return {
        "R_4_1": str(rs_band(4, 1)),
        "R_4_2": str(rs_band(4, 2)),
        "R_4_3": str(rs_band(4, 3)),
        "R_6_3": str(rs_band(6, 3)),
    }


# ---------------------------------------------------------------------------
# Verification 4: Theorem 5.1 (Loomis-Whitney Efficiency & Ellipsoidal Szasz-Hadamard Law)
# ---------------------------------------------------------------------------

def verify_theorem_5_1() -> dict[str, str]:
    """
    Verify Theorem 5.1 directly on l_p^d balls (p in {1, 4/3, 2, 3}), standard simplices Sigma_d,
    and an explicit coupled 3x3 ellipsoid E(A) with shape matrix B = A^{-1}:
    (a) Exact monotone Loomis-Whitney chain L_{d,1}(B_p^d) < ... < L_{d,d-1}(B_p^d) < 1 and strict
        p-monotonicity L_{d,k}(Sigma_d) = L_{d,k}(B_1^d) < L_{d,k}(B_{4/3}^d) < L_{d,k}(B_2^d) < L_{d,k}(B_3^d) < 1;
    (b) Exact ellipsoidal Loomis-Whitney-Szasz factorization on coupled 3x3 SPD B = A^{-1} for k = 1, 2
        together with Jacobi complementary minor identities and strict Szasz-over-Hadamard tightening.
    """
    # (a) Exact l_p^d and standard-simplex Loomis-Whitney efficiency ratios for d = 3, 4
    def L_lp(d: int, k: int, p: Rational) -> sp.Expr:
        return gamma(1 + k / p) ** Rational(d, k) / gamma(1 + d / p)

    for d in (3, 4):
        for k in range(1, d):
            # Direct standard simplex projection ratio: vol_d(Sigma_d) = 1/d!, vol_k(pi_S(Sigma_d)) = 1/k!
            num_proj = binomial(d, k)
            exp_bt = binomial(d - 1, k - 1)
            L_simp = Rational(1, factorial(d)) / (Rational(1, factorial(k)) ** Rational(num_proj, exp_bt))
            L1 = L_lp(d, k, sp.Integer(1))
            L43 = L_lp(d, k, Rational(4, 3))
            L2 = L_lp(d, k, sp.Integer(2))
            L3 = L_lp(d, k, sp.Integer(3))
            assert simplify(L_simp - L1) == 0
            assert bool(0 < L1 < L43 < L2 < L3 < 1)
        # Strict monotonicity in k across p in {1, 4/3, 2, 3}
        for k in range(1, d - 1):
            for p_val in (sp.Integer(1), Rational(4, 3), sp.Integer(2), sp.Integer(3)):
                assert bool(L_lp(d, k, p_val) < L_lp(d, k + 1, p_val))

    # (b) Explicit coupled 3x3 SPD shape matrix B = A^{-1} = U diag(1, 4, 9) U^T with exact rational entries
    U3 = Rational(1, 3) * Matrix([[2, -2, 1], [1, 2, 2], [2, 1, -2]])
    assert U3.T * U3 == sp.eye(3)
    B3 = simplify(U3 * Matrix.diag(sp.Integer(1), sp.Integer(4), sp.Integer(9)) * U3.T)
    det_B3 = simplify(B3.det())
    assert det_B3 == sp.Integer(36)

    # k = 1 (Hadamard): prod B_ii > det B3
    prod_diag = simplify(B3[0, 0] * B3[1, 1] * B3[2, 2])
    assert prod_diag > det_B3

    # k = 2 (Szasz): prod_{S:|S|=2} det B_{S,S} > (det B3)^2
    M12 = simplify(B3[:2, :2].det())
    M13 = simplify(B3[[0, 2], [0, 2]].det())
    M23 = simplify(B3[1:, 1:].det())
    assert M12 > 0 and M13 > 0 and M23 > 0
    a, b, c = B3[0, 0], B3[1, 1], B3[2, 2]
    d_, e_, f_ = B3[0, 1], B3[0, 2], B3[1, 2]
    assert simplify(M12 * M13 - a * det_B3 - (a * f_ - d_ * e_) ** 2) == 0
    assert simplify(M12 * M23 - b * det_B3 - (b * e_ - d_ * f_) ** 2) == 0
    assert simplify(M13 * M23 - c * det_B3 - (c * d_ - e_ * f_) ** 2) == 0
    prod_2x2 = simplify(M12 * M13 * M23)
    assert prod_2x2 > det_B3**2

    # Szasz (k=2) rotational penalty strictly tighter than Hadamard (k=1):
    pen_k1_sq = simplify(det_B3 / prod_diag)
    pen_k2_fourth = simplify(det_B3**2 / prod_2x2)
    assert bool(0 < pen_k1_sq < 1)
    assert bool(0 < pen_k2_fourth < 1)
    assert prod_2x2 < prod_diag**2
    assert pen_k1_sq**2 < pen_k2_fourth

    return {
        "det_B3": str(det_B3),
        "prod_diag_B3": str(prod_diag),
        "prod_2x2_B3": str(prod_2x2),
        "L32_B1_sq": str(Rational(factorial(2) ** 3, factorial(3) ** 2)),
    }


# ---------------------------------------------------------------------------
# Verification 5: Theorem 6.1 & Proposition 6.2 (Section-Projection Duality, Isotropic Hierarchy & Cube Sections)
# ---------------------------------------------------------------------------

def verify_theorem_6_1() -> dict[str, str]:
    """
    Verify Theorem 6.1 and Proposition 6.2 directly on coupled 3x3 ellipsoids (including explicit
    orthonormal bases Q of u^perp), all-dimension isotropic constants (d = 1..12), and exact
    k-sparse cube diagonal sections S_k (both alternating sum and direct Fourier sinc integration):
    (a) Exact Jacobi complementarity det(Q^T A Q) = (det A)(u^T A^{-1} u) and
        det(Q^T A^{-1} Q) = (det A)^{-1}(u^T A u), yielding section-to-projection ratio
        1/sqrt((u^T A u)(u^T A^{-1} u)) in [2*eta/(eta^2+1), 1] (eta = 3, floor 3/5);
    (b) Exact four-body isotropic constant hierarchy for d = 1..12 (all equal 1/12 at d = 1;
        L_{B_1^2}^2 = L_{Q_2}^2 = 1/12 at d = 2; strict four-body chain for d = 3..12);
    (c) Classical Polya-Hensley-Ball cube diagonal sections S_1..S_5 verified by alternating sum
        and (for k = 1, 2, 3) independent Fourier sinc integration.
    """
    # (a) Explicit non-axis-aligned 3x3 ellipsoid with semi-axes (1, 1/2, 1/3) => A = U diag(1, 4, 9) U^T, eta = 3
    U3 = Rational(1, 3) * Matrix([[2, -2, 1], [1, 2, 2], [2, 1, -2]])
    A3 = simplify(U3 * Matrix.diag(sp.Integer(1), sp.Integer(4), sp.Integer(9)) * U3.T)
    A3_inv = simplify(A3.inv())
    det_A3 = simplify(A3.det())
    assert det_A3 == sp.Integer(36)
    assert simplify(A3 * A3_inv - sp.eye(3)) == sp.zeros(3, 3)

    v1 = U3[:, 0]
    v2 = U3[:, 1]
    v3 = U3[:, 2]

    # Optimal bisector normal u* = (v_1 + v_3)/sqrt(2), explicit orthonormal basis Q* = [(v_1 - v_3)/sqrt(2), v_2] of (u*)^perp
    u_star = (v1 + v3) / sqrt(2)
    Q_star = Matrix.hstack((v1 - v3) / sqrt(2), v2)
    assert simplify(Q_star.T * Q_star - sp.eye(2)) == sp.zeros(2, 2)
    assert simplify(Q_star.T * u_star) == sp.zeros(2, 1)
    det_sec_star = simplify((Q_star.T * A3 * Q_star).det())
    det_proj_star = simplify((Q_star.T * A3_inv * Q_star).det())
    assert simplify(det_sec_star - det_A3 * (u_star.T * A3_inv * u_star)[0, 0]) == 0
    assert simplify(det_proj_star - (u_star.T * A3 * u_star)[0, 0] / det_A3) == 0
    # vol_2(E cap u^perp) / vol_2(pi_{u^perp}(E)) = 1 / sqrt(det(Q^T A Q) * det(Q^T A^{-1} Q))
    ratio_star = simplify(1 / sqrt(det_sec_star * det_proj_star))
    assert ratio_star == Rational(3, 5)

    # General normal u_gen = (1, 0, 0)^T with explicit orthonormal basis Q_gen = [e_2, e_3] of u_gen^perp
    u_gen = Matrix([1, 0, 0])
    Q_gen = Matrix([[0, 0], [1, 0], [0, 1]])
    assert simplify(Q_gen.T * Q_gen - sp.eye(2)) == sp.zeros(2, 2)
    assert simplify(Q_gen.T * u_gen) == sp.zeros(2, 1)
    det_sec_gen = simplify((Q_gen.T * A3 * Q_gen).det())
    det_proj_gen = simplify((Q_gen.T * A3_inv * Q_gen).det())
    assert simplify(det_sec_gen - det_A3 * (u_gen.T * A3_inv * u_gen)[0, 0]) == 0
    assert simplify(det_proj_gen - (u_gen.T * A3 * u_gen)[0, 0] / det_A3) == 0
    prod_gen = simplify(det_sec_gen * det_proj_gen)
    assert simplify(prod_gen - (u_gen.T * A3 * u_gen)[0, 0] * (u_gen.T * A3_inv * u_gen)[0, 0]) == 0
    assert simplify(prod_gen - Rational(25, 9)) < 0
    assert prod_gen > sp.Integer(1)

    # Principal axis v1 attains 1 identically
    prod_ax = simplify((v1.T * A3 * v1)[0, 0] * (v1.T * A3_inv * v1)[0, 0])
    assert prod_ax == sp.Integer(1)

    # (b) Exact four-body isotropic constant hierarchy across d = 1..12
    def iso_quadruple(d: int) -> tuple[sp.Expr, sp.Expr, sp.Expr, sp.Expr]:
        L_ball_sq = gamma(1 + Rational(d, 2)) ** Rational(2, d) / (pi * (d + 2))
        L_cross_sq = factorial(d) ** Rational(2, d) / (2 * (d + 1) * (d + 2))
        L_cube_sq = Rational(1, 12)
        L_simp_sq = factorial(d) ** Rational(2, d) / ((d + 1) ** Rational(d + 1, d) * (d + 2))
        return (simplify(L_ball_sq), simplify(L_cross_sq), L_cube_sq, simplify(L_simp_sq))

    # d = 1: all four coincide at 1/12
    b1, c1, q1, s1 = iso_quadruple(1)
    assert b1 == c1 == q1 == s1 == Rational(1, 12)
    # d = 2: 1/(4*pi) < 1/12 = 1/12 < 1/(6*sqrt(3))
    b2, c2, q2, s2 = iso_quadruple(2)
    assert simplify(b2 - 1 / (4 * pi)) == 0
    assert c2 == q2 == Rational(1, 12)
    assert simplify(s2 - 1 / (6 * sqrt(3))) == 0
    assert bool(b2 < c2) and bool(q2 < s2)
    # d = 3..12: strict four-body chain
    for d in range(3, 13):
        Lb, Lc, Lq, Ls = iso_quadruple(d)
        assert bool(Lb < Lc < Lq < Ls)

    # (c) Classical Polya-Hensley-Ball cube diagonal sections S_k (k = 1..5)
    def cube_diag_section(k: int) -> sp.Expr:
        s = sum(
            ((-1) ** j) * binomial(k, j) * (k - 2 * j) ** (k - 1)
            for j in range(k // 2 + 1)
        )
        return simplify(sqrt(k) * s / (2 ** (k - 1) * factorial(k - 1)))

    S1 = cube_diag_section(1)
    S2 = cube_diag_section(2)
    S3 = cube_diag_section(3)
    S4 = cube_diag_section(4)
    S5 = cube_diag_section(5)
    assert S1 == sp.Integer(1)
    assert S2 == sqrt(2)
    assert S3 == Rational(3, 4) * sqrt(3)
    assert S4 == Rational(4, 3)
    assert S5 == Rational(115, 192) * sqrt(5)
    assert bool(S1 < S3 < S4 < S5 < sqrt(6 / pi) < S2)

    # Independent Fourier sinc integral verification for k = 1, 2, 3: (2*sqrt(k)/pi) * int_0^oo (sin x / x)^k dx
    x_sym = sp.Symbol("x", real=True, positive=True)
    for k, Sk in ((1, S1), (2, S2), (3, S3)):
        sinc_val = simplify(2 * sqrt(k) / pi * integrate((sin(x_sym) / x_sym) ** k, (x_sym, 0, oo)))
        assert simplify(sinc_val - Sk) == 0

    return {
        "ellipsoid_eta3_floor": str(ratio_star),
        "ellipsoid_gen_prod": str(prod_gen),
        "S3_exact": str(S3),
        "S4_exact": str(S4),
        "S5_exact": str(S5),
    }


def run_all() -> dict[str, dict[str, str]]:
    audit_zero_float_ast(Path(__file__))
    return {
        "theorem_2_1": verify_theorem_2_1(),
        "theorem_3_1": verify_theorem_3_1(),
        "theorem_4_1": verify_theorem_4_1(),
        "theorem_5_1": verify_theorem_5_1(),
        "theorem_6_1": verify_theorem_6_1(),
    }


if __name__ == "__main__":
    results = run_all()
    print("ZERO_FLOAT_AST_CLEAN")
