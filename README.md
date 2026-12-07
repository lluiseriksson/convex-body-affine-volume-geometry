# Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits, $\ell_p^d$ Mahler-Volume Stability, Iterated-Pyramid Rogers–Shephard Laws, Loomis–Whitney–Szász Ratios, and Isotropic-Constant Hierarchies

[![Verify Convex-Body Affine Volume Geometry](https://github.com/lluiseriksson/convex-body-affine-volume-geometry/actions/workflows/verify.yml/badge.svg)](https://github.com/lluiseriksson/convex-body-affine-volume-geometry/actions/workflows/verify.yml)

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)  
**Licenses:** Manuscript `CC-BY-4.0`, Code & Lean 4 formalization `MIT`

## Main Results

1. **Theorem 2.1 (John-Frame Containment Deficits & Weighted Rankin–John Bounds):** Establishes the exact asymmetric containment-deficit identity $r(d-r) = \sum c_i(1-\langle x, u_i\rangle)(r+\langle x, u_i\rangle) \ge 0$ ($r=\|x\|_2$) certifying John's $d$-containment, single-vertex contact-weight rigidity ($c_- = \frac{d}{d+1}$), and negative-support tightening $r \le \mu d$, alongside the exact contact-Gram conservation law and weighted Rankin–John angle ceiling $\min_{i\neq j}\langle u_i, u_j\rangle \le -\frac{S_2}{d^2 - S_2} \le -\frac{1}{m-1}$.
2. **Theorem 3.1 ($\ell_p^d$ Mahler-Volume Log-Concavity & Blaschke–Santaló Stability):** Proves strict concavity of $\ln M(B_{1/t}^d)$ in $t = 1/p \in [0, 1]$ for all $d \ge 2$ via an explicit positive Laplace kernel, yielding the sharp two-sided quadratic stability sandwich $\frac{1}{2}c_d(\frac{1}{p}-\frac{1}{2})^2 \le \ln\frac{M(B_2^d)}{M(B_p^d)} \le \frac{1}{2}C_d(\frac{1}{p}-\frac{1}{2})^2$ with closed-form trigamma curvatures $(c_d, C_d)$ ($c_2 = 8 - \frac{2\pi^2}{3}, C_2 = \frac{2\pi^2}{3} - 3$).
3. **Theorem 4.1 (Iterated-Pyramid Rogers–Shephard Central Binomial Band Law):** Proves that for every centrally symmetric base $K \subset \mathbb{R}^d$, the $k$-fold pyramid $P^{(k)}(K)\subset\mathbb{R}^n$ ($n=d+k$) has the exact base-independent Rogers–Shephard ratio $R_{n,k} = \sum_{j=0}^{n-k}\binom{n+k}{k+j} = 2^{n+k} - 2\sum_{r=0}^{k-1}\binom{n+k}{r}$, obeying $R_{n,k+1} = 2R_{n,k} - 2\binom{n+k}{k}$ and interpolating strictly from $2^n$ ($k=0$) through $2^{n+1}-2$ ($k=1$) to $\binom{2n}{n}$ ($k=n-1,n$).
4. **Theorem 5.1 (Loomis–Whitney $(k,p)$-Monotonicity & Ellipsoidal Szász Law):** Proves strict $(k,p)$-monotonicity of $\mathcal{L}_{d,k}(B_p^d)$ and the exact ellipsoidal factorization $\mathcal{L}_{d,k}(E(A)) = \mathcal{L}_{d,k}(B_2^d)[\det B / (\prod_{|S|=k}\det B_{S,S})^{1/\binom{d-1}{k-1}}]^{1/2} \le \mathcal{L}_{d,k}(B_2^d)$ ($B=A^{-1}$).
5. **Theorem 6.1 & Proposition 6.2 (Ellipsoidal Section–Projection Duality, Isotropic Hierarchy & Classical Cube Sections):** Proves the sharp ellipsoidal section-to-projection ratio $\in [\frac{2\eta}{\eta^2+1}, 1]$ with exact attainment characterization and an elementary Stirling-free proof of $L_{B_2^d}^2 < L_{B_1^d}^2 < L_{Q_d}^2 = \frac{1}{12} < L_{\Delta_d}^2$ ($d\ge 3$, $L_{B_1^2}^2 = L_{Q_2}^2 = \frac{1}{12}$), complemented by a mechanized evaluation of the classical Pólya–Hensley–Ball sparse cube diagonal sections $S_1 < S_3 < S_4 < S_5 < \sqrt{6/\pi} < S_2 = \sqrt{2}$.

## Independent Machine Verification

- **Standalone Zero-Mathlib Lean 4.36.0** (`lean/ConvexBodyAffineGeometry.lean`, `lean/AuditAxioms.lean`): `26/26` substantive exact `Int`/`Nat`-scaled algebraic, explicit $2\times 2$/$3\times 3$ matrix-coordinate (Hadamard, Szász, and diagonal rigidity), explicit 2D Kantorovich quadratic-form bisector attainment, and ten genuine structural list/$\mathbb{N}$-inductive certificates, `-DwarningAsError=true`, `0 sorry`, core axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
- **AST-Audited Zero-Float SymPy Suite** (`scripts/verify_convex_body_geometry.py`, `tests/test_convex_body_geometry.py`): `ZERO_FLOAT_AST_CLEAN`, `6/6` pytest checks verifying explicit John frames (including a non-simplex 3D square pyramid, non-antipodal 2D frame, and regular hexagon), $\ell_p^d$ trigamma curvatures and $d=2$ cotangent closure, direct 1D/2D Cartesian difference-body integrals, coupled $3\times 3$ ellipsoids with explicit orthonormal bases of $u^\perp$, all-dimension isotropic constants ($d=1\dots 12$), and Pólya–Hensley–Ball cube sections.

```bash
# Lean 4.36.0 build & axiom audit
cd lean && lake build ConvexBodyAffineGeometry && lake env lean -DwarningAsError=true AuditAxioms.lean

# Zero-float SymPy & pytest suite
pytest -v tests/test_convex_body_geometry.py
```
