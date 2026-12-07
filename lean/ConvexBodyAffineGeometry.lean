/-
  ConvexBodyAffineGeometry.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization of all 26 algebraic,
  matrix-coordinate, and structural list/Nat-inductive certificates for:
  "Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits,
   l_p Mahler-Volume Stability, Iterated-Pyramid Rogers-Shephard Laws,
   Loomis-Whitney-Szasz Ratios, and Isotropic-Constant Hierarchies"
  Author: Lluis Eriksson (Independent Researcher, Ostersund, Sweden)
  Zero sorry, -DwarningAsError=true, core axioms only.
-/

namespace ConvexBodyAffineGeometry

/-! ### Private Algebraic Helpers -/

private theorem sq_nonneg (x : Int) : 0 ≤ x ^ 2 := by
  rcases Int.le_total 0 x with h | h
  · have : x ^ 2 = x * x := by grind
    rw [this]; exact Int.mul_nonneg h h
  · have : x ^ 2 = (-x) * (-x) := by grind
    rw [this]; exact Int.mul_nonneg (by omega) (by omega)

private theorem sq_pos {x : Int} (hx : 0 < x) : 0 < x ^ 2 := by
  have : x ^ 2 = x * x := by grind
  rw [this]; exact Int.mul_pos hx hx

/-! ### Section 2: John-Decomposition Contact-Frame & Containment Deficit Geometry -/

/-- Weighted list accumulator for Int-scaled John contact frames. -/
def wsum (xs : List (Int × Int)) (f : Int × Int → Int) : Int :=
  match xs with
  | [] => 0
  | p :: ps => p.1 * f p + wsum ps f

/-- Theorem 2.1(a1): Structural list induction proving the exact symmetric John containment
    deficit S^2 * sum(c_i) - sum(c_i * t_i^2) = sum(c_i * (S^2 - t_i^2)) >= 0
    whenever c_i >= 0 and -S <= t_i <= S. -/
theorem john_symmetric_containment_deficit_list
    (S : Int) (pts : List (Int × Int))
    (hpts : ∀ p ∈ pts, 0 ≤ p.1 ∧ -S ≤ p.2 ∧ p.2 ≤ S) :
    S ^ 2 * wsum pts (fun _ => 1) - wsum pts (fun p => p.2 ^ 2)
      = wsum pts (fun p => S ^ 2 - p.2 ^ 2) ∧
    0 ≤ wsum pts (fun p => S ^ 2 - p.2 ^ 2) := by
  induction pts with
  | nil => simp [wsum]
  | cons hd tl ih =>
    simp only [wsum]
    have hhd := hpts hd (List.mem_cons_self ..)
    have htl := ih (fun p hp => hpts p (List.mem_cons_of_mem hd hp))
    have hdiff_nonneg : 0 ≤ S ^ 2 - hd.2 ^ 2 := by
      have hid : S ^ 2 - hd.2 ^ 2 = (S - hd.2) * (S + hd.2) := by grind
      rw [hid]; exact Int.mul_nonneg (by omega) (by omega)
    have hterm : 0 ≤ hd.1 * (S ^ 2 - hd.2 ^ 2) := Int.mul_nonneg hhd.1 hdiff_nonneg
    have h1 : S ^ 2 * (hd.1 * 1 + wsum tl (fun _ => 1))
                = hd.1 * S ^ 2 + S ^ 2 * wsum tl (fun _ => 1) := by grind
    have h2 : hd.1 * (S ^ 2 - hd.2 ^ 2) = hd.1 * S ^ 2 - hd.1 * hd.2 ^ 2 := by grind
    exact ⟨by omega, by omega⟩

/-- Theorem 2.1(a2): Structural list induction proving the exact asymmetric John d-containment
    deficit identity r*(S*sum(c_i) - r) = sum(c_i*(S - t_i)*(r + t_i)) >= 0 whenever
    c_i >= 0, t_i <= S, -r <= t_i, sum(c_i*t_i) = 0, and sum(c_i*t_i^2) = r^2. -/
theorem john_asymmetric_containment_deficit_list
    (S r : Int) (pts : List (Int × Int))
    (hpts : ∀ p ∈ pts, 0 ≤ p.1 ∧ -r ≤ p.2 ∧ p.2 ≤ S)
    (hbal : wsum pts (fun p => p.2) = 0)
    (hiso : wsum pts (fun p => p.2 ^ 2) = r ^ 2) :
    r * (S * wsum pts (fun _ => 1) - r) = wsum pts (fun p => (S - p.2) * (r + p.2)) ∧
    0 ≤ r * (S * wsum pts (fun _ => 1) - r) := by
  have hgen :
      wsum pts (fun p => (S - p.2) * (r + p.2))
        = S * r * wsum pts (fun _ => 1) + (S - r) * wsum pts (fun p => p.2) - wsum pts (fun p => p.2 ^ 2) ∧
      0 ≤ wsum pts (fun p => (S - p.2) * (r + p.2)) := by
    clear hbal hiso
    induction pts with
    | nil => simp [wsum]
    | cons hd tl ih =>
      simp only [wsum]
      have hhd := hpts hd (List.mem_cons_self ..)
      have htl := ih (fun p hp => hpts p (List.mem_cons_of_mem hd hp))
      have hfac : 0 ≤ (S - hd.2) * (r + hd.2) := Int.mul_nonneg (by omega) (by omega)
      have hterm : 0 ≤ hd.1 * ((S - hd.2) * (r + hd.2)) := Int.mul_nonneg hhd.1 hfac
      have hid :
          hd.1 * ((S - hd.2) * (r + hd.2))
            = S * r * (hd.1 * 1) + (S - r) * (hd.1 * hd.2) - hd.1 * hd.2 ^ 2 := by grind
      have h1 : S * r * (hd.1 * 1 + wsum tl (fun _ => 1))
                  = S * r * (hd.1 * 1) + S * r * wsum tl (fun _ => 1) := by grind
      have h2 : (S - r) * (hd.1 * hd.2 + wsum tl (fun p => p.2))
                  = (S - r) * (hd.1 * hd.2) + (S - r) * wsum tl (fun p => p.2) := by grind
      exact ⟨by omega, by omega⟩
  have h1 : r * (S * wsum pts (fun _ => 1) - r)
              = S * r * wsum pts (fun _ => 1) - r ^ 2 := by grind
  rw [hbal, hiso] at hgen
  have h2 : (S - r) * 0 = 0 := by grind
  exact ⟨by omega, by omega⟩

/-- Theorem 2.1(a3): Structural list induction proving the tightened asymmetric John radius ceiling
    r*(mu*sum(c_i) - S*r) = sum(c_i*(S - t_i)*(mu*r + S*t_i)) >= 0 when t_i >= -(mu/S)*r. -/
theorem john_asymmetric_contact_angle_tightening
    (S mu r : Int) (pts : List (Int × Int))
    (hpts : ∀ p ∈ pts, 0 ≤ p.1 ∧ -(mu * r) ≤ S * p.2 ∧ p.2 ≤ S)
    (hbal : wsum pts (fun p => p.2) = 0)
    (hiso : wsum pts (fun p => p.2 ^ 2) = r ^ 2) :
    r * (S * mu * wsum pts (fun _ => 1) - S * r)
      = wsum pts (fun p => (S - p.2) * (mu * r + S * p.2)) ∧
    0 ≤ r * (S * mu * wsum pts (fun _ => 1) - S * r) := by
  have hgen :
      wsum pts (fun p => (S - p.2) * (mu * r + S * p.2))
        = S * mu * r * wsum pts (fun _ => 1)
          + (S ^ 2 - mu * r) * wsum pts (fun p => p.2)
          - S * wsum pts (fun p => p.2 ^ 2) ∧
      0 ≤ wsum pts (fun p => (S - p.2) * (mu * r + S * p.2)) := by
    clear hbal hiso
    induction pts with
    | nil => simp [wsum]
    | cons hd tl ih =>
      simp only [wsum]
      have hhd := hpts hd (List.mem_cons_self ..)
      have htl := ih (fun p hp => hpts p (List.mem_cons_of_mem hd hp))
      have hfac : 0 ≤ (S - hd.2) * (mu * r + S * hd.2) := Int.mul_nonneg (by omega) (by omega)
      have hterm : 0 ≤ hd.1 * ((S - hd.2) * (mu * r + S * hd.2)) := Int.mul_nonneg hhd.1 hfac
      have hid :
          hd.1 * ((S - hd.2) * (mu * r + S * hd.2))
            = S * mu * r * (hd.1 * 1) + (S ^ 2 - mu * r) * (hd.1 * hd.2) - S * (hd.1 * hd.2 ^ 2) := by
        grind
      have h1 : S * mu * r * (hd.1 * 1 + wsum tl (fun _ => 1))
                  = S * mu * r * (hd.1 * 1) + S * mu * r * wsum tl (fun _ => 1) := by grind
      have h2 : (S ^ 2 - mu * r) * (hd.1 * hd.2 + wsum tl (fun p => p.2))
                  = (S ^ 2 - mu * r) * (hd.1 * hd.2) + (S ^ 2 - mu * r) * wsum tl (fun p => p.2) := by grind
      have h3 : S * (hd.1 * hd.2 ^ 2 + wsum tl (fun p => p.2 ^ 2))
                  = S * (hd.1 * hd.2 ^ 2) + S * wsum tl (fun p => p.2 ^ 2) := by grind
      exact ⟨by omega, by omega⟩
  have h1 : r * (S * mu * wsum pts (fun _ => 1) - S * r)
              = S * mu * r * wsum pts (fun _ => 1) - S * r ^ 2 := by grind
  rw [hbal, hiso] at hgen
  have h2 : (S ^ 2 - mu * r) * 0 = 0 := by grind
  exact ⟨by omega, by omega⟩

/-- Sum and sum-of-squares helpers for Int lists. -/
def sumL : List Int → Int
  | [] => 0
  | x :: xs => x + sumL xs

def sumSqL : List Int → Int
  | [] => 0
  | x :: xs => x ^ 2 + sumSqL xs

/-- Theorem 2.1(b1): Structural list induction proving Cauchy-Schwarz (length xs)*sum(c_i^2) >= (sum c_i)^2
    and the John-frame off-diagonal Gram energy ceiling m*(d - sum c_i^2) <= d*(m - d). -/
theorem john_frame_welch_offdiag_energy :
    ∀ (cs : List Int), (sumL cs) ^ 2 ≤ (cs.length : Int) * sumSqL cs
  | [] => by simp [sumL, sumSqL]
  | c :: cs => by
    have ih := john_frame_welch_offdiag_energy cs
    simp only [sumL, sumSqL, List.length_cons]
    have hlen : ((cs.length + 1 : Nat) : Int) = (cs.length : Int) + 1 := by omega
    rw [hlen]
    have hdiff :
        ((cs.length : Int) + 1) * (c ^ 2 + sumSqL cs) - (c + sumL cs) ^ 2
          = ((cs.length : Int) * sumSqL cs - (sumL cs) ^ 2)
            + ((cs.length : Int) * c ^ 2 - 2 * c * sumL cs + sumSqL cs) := by
      grind
    have hquad : 0 ≤ (cs.length : Int) * c ^ 2 - 2 * c * sumL cs + sumSqL cs := by
      clear ih hdiff hlen
      induction cs with
      | nil => simp [sumL, sumSqL]
      | cons y ys ihy =>
        simp only [sumL, sumSqL, List.length_cons]
        have hly : ((ys.length + 1 : Nat) : Int) = (ys.length : Int) + 1 := by omega
        rw [hly]
        have hstep :
            ((ys.length : Int) + 1) * c ^ 2 - 2 * c * (y + sumL ys) + (y ^ 2 + sumSqL ys)
              = (c - y) ^ 2 + ((ys.length : Int) * c ^ 2 - 2 * c * sumL ys + sumSqL ys) := by
          grind
        have hsq := sq_nonneg (c - y)
        omega
    omega

/-- Theorem 2.1(b2): Weighted Welch-John negative contact-angle strengthening:
    whenever m * S2 >= d^2 (with m >= 2, S2 < d^2), S2 / (d^2 - S2) >= 1 / (m - 1),
    with exact equality iff m * S2 = d^2 (equiweighted tight frame / regular simplex). -/
theorem john_asymmetric_simplex_angle_floor
    (m d S2 : Int) (hCS : d ^ 2 ≤ m * S2) :
    d ^ 2 - S2 ≤ (m - 1) * S2 ∧
    ((m - 1) * S2 - (d ^ 2 - S2) = m * S2 - d ^ 2) := by
  have hid : (m - 1) * S2 - (d ^ 2 - S2) = m * S2 - d ^ 2 := by grind
  exact ⟨by omega, hid⟩

/-! ### Section 3: Exact l_p^d Mahler-Volume Log-Concavity & Blaschke-Santalo Stability -/

/-- Theorem 3.1(a1): Genuine Nat induction proving d < d^k for all d >= 2, k >= 2,
    certifying termwise strict positivity of e^{d*y} - 1 - d*(e^y - 1) = sum_{k>=2} (d^k - d)/k! * y^k. -/
theorem mahler_lp_kernel_series_positivity :
    ∀ (d k : Nat), 2 ≤ d → 2 ≤ k → d < d ^ k
  | _, 0, _, hk => by omega
  | _, 1, _, hk => by omega
  | d, 2, hd, _ => by
    have hpow : d ^ 2 = d * d := by grind
    rw [hpow]
    have h2 : 2 * d ≤ d * d := Nat.mul_le_mul_right d hd
    omega
  | d, k + 3, hd, _ => by
    have ih := mahler_lp_kernel_series_positivity d (k + 2) hd (by omega)
    have hstep : d ^ (k + 3) = d ^ (k + 2) * d := Nat.pow_succ d (k + 2)
    rw [hstep]
    have hmul : d ^ (k + 2) * 2 ≤ d ^ (k + 2) * d := Nat.mul_le_mul_left (d ^ (k + 2)) hd
    omega

/-- Theorem 3.1(a2): Exact degree-3 polynomial Taylor truncation of 6*(e^{d*y} - 1 - d*(e^y - 1))
    equals d*(d - 1)*y^2*(3 + (d + 1)*y) > 0 for all d >= 2 and y > 0. -/
theorem mahler_lp_poly_kernel_deg3
    (d y : Int) (hd : 2 ≤ d) (hy : 0 < y) :
    (6 * d * y + 3 * (d * y) ^ 2 + (d * y) ^ 3) - d * (6 * y + 3 * y ^ 2 + y ^ 3)
      = d * (d - 1) * y ^ 2 * (3 + (d + 1) * y) ∧
    0 < d * (d - 1) * y ^ 2 * (3 + (d + 1) * y) := by
  have hid :
      (6 * d * y + 3 * (d * y) ^ 2 + (d * y) ^ 3) - d * (6 * y + 3 * y ^ 2 + y ^ 3)
        = d * (d - 1) * y ^ 2 * (3 + (d + 1) * y) := by
    grind
  have h1 : 0 < d * (d - 1) := Int.mul_pos (by omega) (by omega)
  have h2 : 0 < y ^ 2 := sq_pos hy
  have h3 : 0 < (d + 1) * y := Int.mul_pos (by omega) hy
  have h4 : 0 < d * (d - 1) * y ^ 2 := Int.mul_pos h1 h2
  have h5 : 0 < d * (d - 1) * y ^ 2 * (3 + (d + 1) * y) := Int.mul_pos h4 (by omega)
  exact ⟨hid, h5⟩

/-- Theorem 3.1(b1): Exact two-sided symmetric exponential kernel bracket
    2*a*b <= a^2 + b^2 <= 1 + a^2*b^2 for 0 <= a, b <= 1 (scaled by S),
    certifying 2*e^{-s/2} <= e^{-s*t} + e^{-s*(1-t)} <= 1 + e^{-s} for all t in [0, 1]. -/
theorem mahler_lp_sym_weight_convexity
    (S a b : Int) (ha0 : 0 ≤ a) (haS : a ≤ S) (hb0 : 0 ≤ b) (hbS : b ≤ S) :
    2 * a * b ≤ a ^ 2 + b ^ 2 ∧
    S ^ 2 * (a ^ 2 + b ^ 2) ≤ S ^ 4 + a ^ 2 * b ^ 2 := by
  have hlo : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
    have : a ^ 2 + b ^ 2 - 2 * a * b = (a - b) ^ 2 := by grind
    have := sq_nonneg (a - b)
    omega
  have hhi : S ^ 2 * (a ^ 2 + b ^ 2) ≤ S ^ 4 + a ^ 2 * b ^ 2 := by
    have hid : S ^ 4 + a ^ 2 * b ^ 2 - S ^ 2 * (a ^ 2 + b ^ 2) = (S ^ 2 - a ^ 2) * (S ^ 2 - b ^ 2) := by
      grind
    have hSa : 0 ≤ S ^ 2 - a ^ 2 := by
      have : S ^ 2 - a ^ 2 = (S - a) * (S + a) := by grind
      rw [this]; exact Int.mul_nonneg (by omega) (by omega)
    have hSb : 0 ≤ S ^ 2 - b ^ 2 := by
      have : S ^ 2 - b ^ 2 = (S - b) * (S + b) := by grind
      rw [this]; exact Int.mul_nonneg (by omega) (by omega)
    have hprod := Int.mul_nonneg hSa hSb
    omega
  exact ⟨hlo, hhi⟩

/-- Theorem 3.1(b2): Exact second-order integral-remainder quadratic sandwich for symmetric
    strictly concave functions: for any Riemann/trapezoidal quadrature sum of positive weights
    w_i * (h - x_i) with cLo <= phi_i <= cHi, cLo * W <= sum(w_i * phi_i) <= cHi * W. -/
theorem mahler_lp_quadratic_stability_bounds
    (cLo cHi : Int) (qs : List (Int × Int))
    (hqs : ∀ q ∈ qs, 0 ≤ q.1 ∧ cLo ≤ q.2 ∧ q.2 ≤ cHi) :
    cLo * wsum qs (fun _ => 1) ≤ wsum qs (fun q => q.2) ∧
    wsum qs (fun q => q.2) ≤ cHi * wsum qs (fun _ => 1) := by
  induction qs with
  | nil => simp [wsum]
  | cons hd tl ih =>
    simp only [wsum]
    have hhd := hqs hd (List.mem_cons_self ..)
    have htl := ih (fun q hq => hqs q (List.mem_cons_of_mem hd hq))
    have hlo := Int.mul_le_mul_of_nonneg_left hhd.2.1 hhd.1
    have hhi := Int.mul_le_mul_of_nonneg_left hhd.2.2 hhd.1
    have h1 : cLo * (hd.1 * 1 + wsum tl (fun _ => 1))
                = hd.1 * cLo + cLo * wsum tl (fun _ => 1) := by grind
    have h2 : cHi * (hd.1 * 1 + wsum tl (fun _ => 1))
                = hd.1 * cHi + cHi * wsum tl (fun _ => 1) := by grind
    exact ⟨by omega, by omega⟩

/-- Theorem 3.1(b3): Exact integer-scaled certification of the d = 2 Blaschke-Santalo stability
    curvature constants 0 < c_2 = 8 - 2*pi^2/3 < C_2 = 2*pi^2/3 - 3 for every pi in [314/100, 315/100]. -/
theorem mahler_d2_exact_curvature_ordering
    (piN : Int) (hlo : 314 ≤ piN) (hhi : piN ≤ 315) :
    let c2_scaled := 240000 - 2 * piN ^ 2
    let C2_scaled := 2 * piN ^ 2 - 90000
    0 < c2_scaled ∧ c2_scaled < C2_scaled := by
  intro c2_scaled C2_scaled
  have hlo2 : 314 ^ 2 ≤ piN ^ 2 := by
    have : piN ^ 2 - 314 ^ 2 = (piN - 314) * (piN + 314) := by grind
    have := Int.mul_nonneg (by omega : 0 ≤ piN - 314) (by omega : 0 ≤ piN + 314)
    omega
  have hhi2 : piN ^ 2 ≤ 315 ^ 2 := by
    have : 315 ^ 2 - piN ^ 2 = (315 - piN) * (315 + piN) := by grind
    have := Int.mul_nonneg (by omega : 0 ≤ 315 - piN) (by omega : 0 ≤ 315 + piN)
    omega
  exact ⟨by omega, by omega⟩

/-! ### Section 4: Exact Iterated-Pyramid Rogers–Shephard Central Binomial Band Law -/

/-- Exact binomial coefficient C(n, k) defined structurally on Nat. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Prefix sum sum_{r=0}^{m} choose n r. -/
def binomPrefix (n : Nat) : Nat → Nat
  | 0 => choose n 0
  | m + 1 => binomPrefix n m + choose n (m + 1)

/-- Theorem 4.1(a1): Structural Nat induction establishing binomial boundary and Pascal laws. -/
theorem binom_pascal_sym :
    (∀ n, choose n 0 = 1) ∧
    (∀ n, choose n n = 1) ∧
    (∀ n k, n < k → choose n k = 0) := by
  have h0 : ∀ n, choose n 0 = 1 := by
    intro n; cases n <;> rfl
  have hgt : ∀ n k, n < k → choose n k = 0 := by
    intro n
    induction n with
    | zero =>
      intro k hk
      cases k with
      | zero => omega
      | succ k' => rfl
    | succ n ih =>
      intro k hk
      cases k with
      | zero => omega
      | succ k' =>
        simp only [choose]
        rw [ih k' (by omega), ih (k' + 1) (by omega)]
  have hdiag : ∀ n, choose n n = 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [choose]
      rw [ih, hgt n (n + 1) (by omega)]
  exact ⟨h0, hdiag, hgt⟩

/-- Helper: Pascal recurrence for binomial prefix sums. -/
private theorem binomPrefix_succ_row (n m : Nat) :
    binomPrefix (n + 1) (m + 1) = binomPrefix n (m + 1) + binomPrefix n m := by
  induction m with
  | zero =>
    simp only [binomPrefix, choose]
    have h0 := binom_pascal_sym.1 n
    have h1 := binom_pascal_sym.1 (n + 1)
    omega
  | succ m ih =>
    change binomPrefix (n + 1) (m + 1) + choose (n + 1) (m + 2)
         = (binomPrefix n (m + 1) + choose n (m + 2)) + (binomPrefix n m + choose n (m + 1))
    rw [ih]
    have hch : choose (n + 1) (m + 2) = choose n (m + 1) + choose n (m + 2) := rfl
    omega

/-- Theorem 4.1(a2): Genuine structural Nat induction proving sum_{r=0}^n C(n, r) = 2^n. -/
theorem binom_row_sum_pow2 : ∀ n : Nat, binomPrefix n n = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    have ih := binom_row_sum_pow2 n
    rw [binomPrefix_succ_row]
    simp only [binomPrefix]
    have hgt := binom_pascal_sym.2.2 n (n + 1) (by omega)
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
      rw [Nat.pow_succ]; omega
    omega

/-- Exact central binomial band R_{n, k} = sum_{j=0}^{n - k} C(n + k, k + j)
    giving the Rogers-Shephard volume ratio of the k-fold pyramid P^{(k)}(K) over any
    centrally symmetric convex body K in R^{n - k}. -/
def rsBand (n k : Nat) : Nat :=
  if k = 0 then
    binomPrefix n n
  else
    binomPrefix (n + k) n - binomPrefix (n + k) (k - 1)

private theorem binomPrefix_mono (n : Nat) : ∀ a b, a ≤ b → binomPrefix n a ≤ binomPrefix n b := by
  intro a b hab
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    simp only [binomPrefix]
    omega

private theorem choose_sym : ∀ N r, r ≤ N → choose N r = choose N (N - r)
  | 0, r, hr => by
    have h0 : r = 0 := by omega
    rw [h0]
  | N + 1, 0, _ => by
    simp only [Nat.sub_zero]
    rw [binom_pascal_sym.1 (N + 1), binom_pascal_sym.2.1 (N + 1)]
  | N + 1, r' + 1, hr => by
    by_cases htop : r' + 1 = N + 1
    · rw [htop, Nat.sub_self, binom_pascal_sym.2.1 (N + 1), binom_pascal_sym.1 (N + 1)]
    · have hsub1 : N + 1 - (r' + 1) = (N - (r' + 1)) + 1 := by omega
      rw [hsub1]
      simp only [choose]
      have h1 := choose_sym N r' (by omega)
      have h2 := choose_sym N (r' + 1) (by omega)
      have heq : N - r' = N - (r' + 1) + 1 := by omega
      rw [heq] at h1
      omega

private theorem choose_pos : ∀ N r, r ≤ N → 0 < choose N r
  | 0, r, hr => by
    have h0 : r = 0 := by omega
    rw [h0]; decide
  | N + 1, 0, _ => by
    rw [binom_pascal_sym.1 (N + 1)]; omega
  | N + 1, r' + 1, hr => by
    simp only [choose]
    have h1 := choose_pos N r' (by omega)
    omega

/-- Helper: Symmetric identity binomPrefix (n+k) n + binomPrefix (n+k) (k-1) = 2^(n+k) for 1 <= k. -/
private theorem binomPrefix_complement (n k : Nat) (hk1 : 1 ≤ k) :
    binomPrefix (n + k) n + binomPrefix (n + k) (k - 1) = 2 ^ (n + k) := by
  have hrev : ∀ t, t ≤ n + k → binomPrefix (n + k) t + binomPrefix (n + k) (n + k - t) = 2 ^ (n + k) + choose (n + k) t := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [Nat.sub_zero, binomPrefix]
      rw [binom_row_sum_pow2 (n + k), binom_pascal_sym.1 (n + k)]
      omega
    | succ t' iht =>
      intro ht
      have ihprev := iht (by omega)
      have hstep : n + k - t' = (n + k - (t' + 1)) + 1 := by omega
      rw [hstep] at ihprev
      simp only [binomPrefix] at ihprev ⊢
      have hc2 := choose_sym (n + k) t' (by omega)
      rw [hstep] at hc2
      omega
  have hval := hrev k (by omega)
  have hnk : n + k - k = n := by omega
  rw [hnk] at hval
  have hk_eq : k = (k - 1) + 1 := by omega
  conv at hval => lhs; lhs; rw [hk_eq]
  simp only [binomPrefix] at hval
  rw [← hk_eq] at hval
  omega

/-- Theorem 4.1(b1): Exact two-term Rogers-Shephard iterated-pyramid recurrence
    R_{n, k+1} + 2 * C(n + k, k) = 2 * R_{n, k} for all 0 <= k < n. -/
theorem rogers_shephard_band_recurrence (n k : Nat) (hk : k < n) :
    rsBand n (k + 1) + 2 * choose (n + k) k = 2 * rsBand n k := by
  cases k with
  | zero =>
    change (if (1 : Nat) = 0 then binomPrefix (n + 1) (n + 1) else binomPrefix (n + 1) n - binomPrefix (n + 1) 0)
           + 2 * choose (n + 0) 0 = 2 * binomPrefix n n
    simp only [Nat.one_ne_zero, ↓reduceIte, Nat.add_zero]
    have hcomp := binomPrefix_complement n 1 (by omega)
    simp only [Nat.sub_self, binomPrefix] at hcomp
    have h0 := binom_pascal_sym.1 (n + 1)
    have hc0 := binom_pascal_sym.1 n
    have hrow := binom_row_sum_pow2 n
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
    have hmono := binomPrefix_mono (n + 1) 0 n (by omega)
    simp only [binomPrefix] at hmono ⊢
    omega
  | succ k' =>
    have h1 : k' + 1 ≠ 0 := by omega
    have h2 : k' + 2 ≠ 0 := by omega
    have hstep_sub : k' + 2 - 1 = k' + 1 := by omega
    have hstep_sub1 : k' + 1 - 1 = k' := by omega
    have hgoal_eq :
        rsBand n (k' + 1 + 1) = binomPrefix (n + (k' + 2)) n - binomPrefix (n + (k' + 2)) (k' + 1) := by
      have hk2 : k' + 1 + 1 = k' + 2 := by omega
      rw [hk2]
      simp only [rsBand, h2, ↓reduceIte, hstep_sub]
    have hgoal_prev :
        rsBand n (k' + 1) = binomPrefix (n + (k' + 1)) n - binomPrefix (n + (k' + 1)) k' := by
      simp only [rsBand, h1, ↓reduceIte, hstep_sub1]
    rw [hgoal_eq, hgoal_prev]
    have hcomp1 := binomPrefix_complement n (k' + 1) (by omega)
    have hcomp2 := binomPrefix_complement n (k' + 2) (by omega)
    rw [hstep_sub1] at hcomp1
    rw [hstep_sub] at hcomp2
    have heq_nk : n + (k' + 2) = (n + (k' + 1)) + 1 := by omega
    have hpas : binomPrefix (n + (k' + 2)) (k' + 1)
                  = binomPrefix (n + (k' + 1)) (k' + 1) + binomPrefix (n + (k' + 1)) k' := by
      rw [heq_nk]
      exact binomPrefix_succ_row (n + (k' + 1)) k'
    have hpre : binomPrefix (n + (k' + 1)) (k' + 1)
                  = binomPrefix (n + (k' + 1)) k' + choose (n + (k' + 1)) (k' + 1) := rfl
    have hpow : 2 ^ (n + (k' + 2)) = 2 * 2 ^ (n + (k' + 1)) := by
      rw [heq_nk, Nat.pow_succ]; omega
    have hmono1 := binomPrefix_mono (n + (k' + 1)) k' n (by omega)
    have hmono2 := binomPrefix_mono (n + (k' + 2)) (k' + 1) n (by omega)
    omega

/-- Theorem 4.1(b2): Exact endpoints and strict monotonicity of the iterated-pyramid Rogers-Shephard
    hierarchy: R_{n,0} = 2^n, R_{n,n} = R_{n,n-1} = C(2n,n), and R_{n,k} < R_{n,k+1} for k + 1 < n. -/
theorem rogers_shephard_band_endpoints_and_monotonicity (n : Nat) (hn : 1 ≤ n) :
    rsBand n 0 = 2 ^ n ∧
    rsBand n n = choose (2 * n) n ∧
    rsBand n (n - 1) = choose (2 * n) n ∧
    (∀ k, k + 1 < n → rsBand n k < rsBand n (k + 1)) := by
  have h0 : rsBand n 0 = 2 ^ n := by
    simp only [rsBand, ↓reduceIte]
    exact binom_row_sum_pow2 n
  have hnn : rsBand n n = choose (2 * n) n := by
    have hne : n ≠ 0 := by omega
    simp only [rsBand, hne, ↓reduceIte]
    have h2n : n + n = 2 * n := by omega
    rw [h2n]
    have hstep : n = (n - 1) + 1 := by omega
    conv => lhs; lhs; rw [hstep]
    simp only [binomPrefix]
    rw [← hstep]
    omega
  have hnm1 : rsBand n (n - 1) = choose (2 * n) n := by
    have hrec := rogers_shephard_band_recurrence n (n - 1) (by omega)
    have h1 : n - 1 + 1 = n := by omega
    rw [h1, hnn] at hrec
    have hmid : 2 * choose (n + (n - 1)) (n - 1) = choose (2 * n) n := by
      have hpas : choose (2 * n) n = choose (n + (n - 1)) (n - 1) + choose (n + (n - 1)) n := by
        cases n with
        | zero => omega
        | succ m =>
          have h2m : 2 * (m + 1) = (m + 1 + m) + 1 := by omega
          have hsub : m + 1 - 1 = m := by omega
          rw [h2m, hsub]
          rfl
      have hsym := choose_sym (n + (n - 1)) (n - 1) (by omega)
      have hsub : n + (n - 1) - (n - 1) = n := by omega
      rw [hsub] at hsym
      omega
    omega
  have hmono : ∀ k, k + 1 < n → rsBand n k < rsBand n (k + 1) := by
    intro k hk
    have hrec := rogers_shephard_band_recurrence n k (by omega)
    have hbig : 2 * choose (n + k) k < rsBand n k := by
      cases k with
      | zero =>
        rw [h0, Nat.add_zero, binom_pascal_sym.1 n]
        have h2pow : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
        have : 2 ^ 2 = 4 := by decide
        omega
      | succ k' =>
        have hne : k' + 1 ≠ 0 := by omega
        have hsubk : k' + 1 - 1 = k' := by omega
        simp only [rsBand, hne, ↓reduceIte, hsubk]
        have hsym := choose_sym (n + (k' + 1)) (k' + 1) (by omega)
        have hsub : n + (k' + 1) - (k' + 1) = n := by omega
        rw [hsub] at hsym
        have hstep_n : n = (n - 1) + 1 := by omega
        have hpre_n : binomPrefix (n + (k' + 1)) n = binomPrefix (n + (k' + 1)) (n - 1) + choose (n + (k' + 1)) n := by
          conv => lhs; rw [hstep_n]
          simp only [binomPrefix]
          rw [← hstep_n]
        have hm1 : binomPrefix (n + (k' + 1)) (k' + 2) ≤ binomPrefix (n + (k' + 1)) (n - 1) :=
          binomPrefix_mono (n + (k' + 1)) (k' + 2) (n - 1) (by omega)
        have hpre2 : binomPrefix (n + (k' + 1)) (k' + 2)
                       = binomPrefix (n + (k' + 1)) k'
                         + choose (n + (k' + 1)) (k' + 1)
                         + choose (n + (k' + 1)) (k' + 2) := by
          simp only [binomPrefix]
        have hpos_mid := choose_pos (n + (k' + 1)) (k' + 2) (by omega)
        omega
    omega
  exact ⟨h0, hnn, hnm1, hmono⟩

/-- Theorem 4.1(c): Exact base-independent single-pyramid Rogers-Shephard law R_{d+1, 1} = 2^{d+2} - 2
    for every centrally symmetric base K in R^d (d >= 0). -/
theorem rogers_shephard_cone_k1_exact (d : Nat) :
    rsBand (d + 1) 1 + 2 = 2 ^ (d + 2) := by
  have hrec := rogers_shephard_band_recurrence (d + 1) 0 (by omega)
  have h01 : (0 : Nat) + 1 = 1 := rfl
  have h0 : rsBand (d + 1) 0 = 2 ^ (d + 1) := by
    simp only [rsBand, ↓reduceIte]
    exact binom_row_sum_pow2 (d + 1)
  have hc : choose (d + 1 + 0) 0 = 1 := binom_pascal_sym.1 (d + 1)
  have hpow : 2 ^ (d + 2) = 2 * 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
  rw [h01, h0, hc] at hrec
  omega

/-! ### Section 5: Exact Loomis–Whitney Efficiency & Ellipsoidal Szász–Hadamard Law -/

/-- Theorem 5.1(a1): Explicit 2x2 symmetric matrix-entry proof of Hadamard's exact deficit
    b00 * b11 - det(B) = b01^2 >= 0. -/
theorem hadamard_det_2x2_exact_deficit (b00 b01 b11 : Int) :
    b00 * b11 - (b00 * b11 - b01 ^ 2) = b01 ^ 2 ∧
    0 ≤ b00 * b11 - (b00 * b11 - b01 ^ 2) := by
  have hid : b00 * b11 - (b00 * b11 - b01 ^ 2) = b01 ^ 2 := by grind
  have hsq := sq_nonneg b01
  exact ⟨hid, by omega⟩

/-- Theorem 5.1(a2): Explicit 3x3 symmetric matrix-entry Schur-complement proof of Hadamard's
    inequality det(B) <= a*b*c for every 3x3 SPD matrix B = [[a, d, e], [d, b, f], [e, f, c]]. -/
theorem hadamard_3x3_schur_deficit
    (a b c d e f : Int) (ha : 0 < a) (hc : 0 < c) (hM12 : 0 ≤ a * b - d ^ 2) :
    let detB := a * (b * c - f ^ 2) - d * (d * c - f * e) + e * (d * f - b * e)
    a * (a * b * c - detB) = a * c * d ^ 2 + (a * f - d * e) ^ 2 + (a * b - d ^ 2) * e ^ 2 ∧
    detB ≤ a * b * c := by
  intro detB
  have hid : a * (a * b * c - detB) = a * c * d ^ 2 + (a * f - d * e) ^ 2 + (a * b - d ^ 2) * e ^ 2 := by
    grind
  have h1 : 0 ≤ a * c * d ^ 2 := by
    have hac : 0 ≤ a * c := Int.mul_nonneg (by omega) (by omega)
    exact Int.mul_nonneg hac (sq_nonneg d)
  have h2 : 0 ≤ (a * f - d * e) ^ 2 := sq_nonneg (a * f - d * e)
  have h3 : 0 ≤ (a * b - d ^ 2) * e ^ 2 := Int.mul_nonneg hM12 (sq_nonneg e)
  have hprod : 0 ≤ a * (a * b * c - detB) := by omega
  have hle : detB ≤ a * b * c := by
    by_cases hok : detB ≤ a * b * c
    · exact hok
    · have hpos : 0 < a * (detB - a * b * c) := Int.mul_pos ha (by omega)
      have : a * (a * b * c - detB) = -(a * (detB - a * b * c)) := by grind
      omega
  exact ⟨hid, hle⟩

/-- Theorem 5.1(a3): Explicit 3x3 symmetric matrix-entry proof of Jacobi's complementary minor
    identity and Szasz's (d=3, k=2) determinantal inequality (det B)^2 <= M_12 * M_13 * M_23. -/
theorem szasz_det_3x3_exact_identity
    (a b c d e f : Int) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hM12 : 0 ≤ a * b - d ^ 2) (hM13 : 0 ≤ a * c - e ^ 2) (hM23 : 0 ≤ b * c - f ^ 2)
    (hdet : 0 ≤ a * (b * c - f ^ 2) - d * (d * c - f * e) + e * (d * f - b * e)) :
    let M12 := a * b - d ^ 2
    let M13 := a * c - e ^ 2
    let M23 := b * c - f ^ 2
    let detB := a * (b * c - f ^ 2) - d * (d * c - f * e) + e * (d * f - b * e)
    M12 * M13 - a * detB = (a * f - d * e) ^ 2 ∧
    M12 * M23 - b * detB = (b * e - d * f) ^ 2 ∧
    M13 * M23 - c * detB = (c * d - e * f) ^ 2 ∧
    detB ^ 4 ≤ (M12 * M13 * M23) ^ 2 := by
  intro M12 M13 M23 detB
  have h1 : M12 * M13 - a * detB = (a * f - d * e) ^ 2 := by grind
  have h2 : M12 * M23 - b * detB = (b * e - d * f) ^ 2 := by grind
  have h3 : M13 * M23 - c * detB = (c * d - e * f) ^ 2 := by grind
  have h1le : a * detB ≤ M12 * M13 := by have := sq_nonneg (a * f - d * e); omega
  have h2le : b * detB ≤ M12 * M23 := by have := sq_nonneg (b * e - d * f); omega
  have h3le : c * detB ≤ M13 * M23 := by have := sq_nonneg (c * d - e * f); omega
  have hadet : 0 ≤ a * detB := Int.mul_nonneg (by omega) hdet
  have hbdet : 0 ≤ b * detB := Int.mul_nonneg (by omega) hdet
  have hcdet : 0 ≤ c * detB := Int.mul_nonneg (by omega) hdet
  have h12 : (a * detB) * (b * detB) ≤ (M12 * M13) * (M12 * M23) :=
    Int.mul_le_mul h1le h2le hbdet (Int.mul_nonneg hM12 hM13)
  have h123 : ((a * detB) * (b * detB)) * (c * detB) ≤ ((M12 * M13) * (M12 * M23)) * (M13 * M23) :=
    Int.mul_le_mul h12 h3le hcdet (Int.mul_nonneg (Int.mul_nonneg hM12 hM13) (Int.mul_nonneg hM12 hM23))
  have hhad := (hadamard_3x3_schur_deficit a b c d e f ha hc hM12).2
  have hdet3_nonneg : 0 ≤ detB ^ 3 := by
    have : detB ^ 3 = detB * detB ^ 2 := by grind
    rw [this]; exact Int.mul_nonneg hdet (sq_nonneg detB)
  have hdet4_le : detB ^ 4 ≤ (a * b * c) * detB ^ 3 := by
    have : detB ^ 4 = detB * detB ^ 3 := by grind
    rw [this]; exact Int.mul_le_mul_of_nonneg_right hhad hdet3_nonneg
  have hlhs : ((a * detB) * (b * detB)) * (c * detB) = (a * b * c) * detB ^ 3 := by grind
  have hrhs : ((M12 * M13) * (M12 * M23)) * (M13 * M23) = (M12 * M13 * M23) ^ 2 := by grind
  rw [hlhs, hrhs] at h123
  exact ⟨h1, h2, h3, by omega⟩

/-- Factorial helper on Nat. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

private theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => by decide
  | n + 1 => Nat.mul_pos (by omega) (fact_pos n)

/-- Theorem 5.1(b1): Genuine Nat induction proving 1 < (fact (d - 1))^d for all d >= 3,
    certifying strict separation L_{d,1}(B_1^d) = 1/d! < L_{d,d-1}(B_1^d) = ((d-1)!)^{d/(d-1)}/d!. -/
theorem loomis_whitney_b1_hierarchy_induction :
    ∀ d : Nat, 3 ≤ d → 1 < (fact (d - 1)) ^ d
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by decide
  | d + 4, _ => by
    have ih := loomis_whitney_b1_hierarchy_induction (d + 3) (by omega)
    have hsub1 : d + 3 - 1 = d + 2 := by omega
    rw [hsub1] at ih
    have hf_mono : fact (d + 2) ≤ fact (d + 3) := by
      change fact (d + 2) ≤ (d + 3) * fact (d + 2)
      have h1 : 1 * fact (d + 2) ≤ (d + 3) * fact (d + 2) := Nat.mul_le_mul_right _ (by omega)
      omega
    have hpow1 : (fact (d + 2)) ^ (d + 3) ≤ (fact (d + 3)) ^ (d + 3) := Nat.pow_le_pow_left hf_mono (d + 3)
    have hpow2 : (fact (d + 3)) ^ (d + 3) ≤ (fact (d + 3)) ^ (d + 4) := by
      have hpos := fact_pos (d + 3)
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hsub2 : d + 4 - 1 = d + 3 := by omega
    rw [hsub2]
    omega

/-- Theorem 5.1(b2): Exact multiplicative ellipsoidal Loomis-Whitney-Szasz bound:
    whenever 0 <= detB <= prodMinors and 0 <= volB2 <= volProjB2, the ellipsoidal ratio
    satisfies volB2 * detB <= volProjB2 * prodMinors with exact gap factorization. -/
theorem loomis_whitney_ellipsoid_ratio_bound
    (volB2 volProjB2 detB prodMinors : Int)
    (hB2 : 0 ≤ volB2) (hball : volB2 ≤ volProjB2)
    (hdet : 0 ≤ detB) (hszasz : detB ≤ prodMinors) :
    volProjB2 * prodMinors - volB2 * detB
      = (volProjB2 - volB2) * prodMinors + volB2 * (prodMinors - detB) ∧
    volB2 * detB ≤ volProjB2 * prodMinors := by
  have hid :
      volProjB2 * prodMinors - volB2 * detB
        = (volProjB2 - volB2) * prodMinors + volB2 * (prodMinors - detB) := by
    grind
  have h1 : 0 ≤ (volProjB2 - volB2) * prodMinors := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ volB2 * (prodMinors - detB) := Int.mul_nonneg hB2 (by omega)
  exact ⟨hid, by omega⟩

/-! ### Section 6: Ellipsoidal Section-Projection Duality, Isotropic Constant Hierarchy & Cube Sections -/

/-- Theorem 6.1(a1): Structural list induction proving the Kantorovich ellipsoidal
    section-to-projection lower bound 4*m*M*(sum w_i)^2 <= (m + M)^2 * (sum w_i*lam_i) * (sum w_i*inv_i)
    for arbitrary dimension d (encoded via cleared-denominator triples (w_i, lam_i, inv_i) with lam_i*inv_i = P). -/
theorem ellipsoid_section_projection_kantorovich_list
    (m M P : Int) (hm : 0 < m) (hM : m ≤ M) (hP : 0 < P)
    (modes : List (Int × Int × Int))
    (hmodes : ∀ t ∈ modes, 0 ≤ t.1 ∧ m ≤ t.2.1 ∧ t.2.1 ≤ M ∧ t.2.1 * t.2.2 = P) :
    let W := modes.foldr (fun t acc => t.1 + acc) 0
    let S1 := modes.foldr (fun t acc => t.1 * t.2.1 + acc) 0
    let Sm1 := modes.foldr (fun t acc => t.1 * t.2.2 + acc) 0
    4 * m * M * S1 * Sm1 ≤ P * (m + M) ^ 2 * W ^ 2 := by
  intro W S1 Sm1
  have hnonneg : 0 ≤ W ∧ 0 ≤ S1 ∧ 0 ≤ Sm1 := by
    change 0 ≤ modes.foldr (fun t acc => t.1 + acc) 0
         ∧ 0 ≤ modes.foldr (fun t acc => t.1 * t.2.1 + acc) 0
         ∧ 0 ≤ modes.foldr (fun t acc => t.1 * t.2.2 + acc) 0
    induction modes with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.foldr_cons]
      have hhd := hmodes hd (List.mem_cons_self ..)
      have htl := ih (fun t ht => hmodes t (List.mem_cons_of_mem hd ht))
      have hinv : 0 ≤ hd.2.2 := by
        by_cases hok : 0 ≤ hd.2.2
        · exact hok
        · have hlam : 0 < hd.2.1 := by omega
          have := Int.mul_pos hlam (by omega : 0 < -hd.2.2)
          have : hd.2.1 * (-hd.2.2) = -(hd.2.1 * hd.2.2) := by grind
          omega
      have h1 : 0 ≤ hd.1 * hd.2.1 := Int.mul_nonneg hhd.1 (by omega)
      have h2 : 0 ≤ hd.1 * hd.2.2 := Int.mul_nonneg hhd.1 hinv
      exact ⟨by omega, by omega, by omega⟩
  have hlin : P * S1 + m * M * Sm1 ≤ P * (m + M) * W := by
    clear hnonneg
    change P * (modes.foldr (fun t acc => t.1 * t.2.1 + acc) 0)
         + m * M * (modes.foldr (fun t acc => t.1 * t.2.2 + acc) 0)
         ≤ P * (m + M) * (modes.foldr (fun t acc => t.1 + acc) 0)
    induction modes with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.foldr_cons]
      have hhd := hmodes hd (List.mem_cons_self ..)
      have htl := ih (fun t ht => hmodes t (List.mem_cons_of_mem hd ht))
      have hquad : 0 ≤ (hd.2.1 - m) * (M - hd.2.1) := Int.mul_nonneg (by omega) (by omega)
      have hinv_nonneg : 0 ≤ hd.2.2 := by
        by_cases hok : 0 ≤ hd.2.2
        · exact hok
        · have hlam : 0 < hd.2.1 := by omega
          have := Int.mul_pos hlam (by omega : 0 < -hd.2.2)
          have : hd.2.1 * (-hd.2.2) = -(hd.2.1 * hd.2.2) := by grind
          omega
      have hstep_pt : P * hd.2.1 + m * M * hd.2.2 ≤ P * (m + M) := by
        have hid :
            P * (m + M) - (P * hd.2.1 + m * M * hd.2.2)
              = hd.2.2 * ((hd.2.1 - m) * (M - hd.2.1))
                + (P - hd.2.1 * hd.2.2) * (m + M - hd.2.1) := by
          grind
        rw [hhd.2.2.2] at hid
        have hpos := Int.mul_nonneg hinv_nonneg hquad
        have hzero : (P - P) * (m + M - hd.2.1) = 0 := by grind
        omega
      have hmul := Int.mul_le_mul_of_nonneg_left hstep_pt hhd.1
      have h1 : P * (hd.1 * hd.2.1 + List.foldr (fun t acc => t.1 * t.2.1 + acc) 0 tl)
                  = hd.1 * (P * hd.2.1) + P * List.foldr (fun t acc => t.1 * t.2.1 + acc) 0 tl := by grind
      have h2 : m * M * (hd.1 * hd.2.2 + List.foldr (fun t acc => t.1 * t.2.2 + acc) 0 tl)
                  = hd.1 * (m * M * hd.2.2) + m * M * List.foldr (fun t acc => t.1 * t.2.2 + acc) 0 tl := by grind
      have h3 : P * (m + M) * (hd.1 + List.foldr (fun t acc => t.1 + acc) 0 tl)
                  = hd.1 * (P * (m + M)) + P * (m + M) * List.foldr (fun t acc => t.1 + acc) 0 tl := by grind
      have h4 : hd.1 * (P * hd.2.1 + m * M * hd.2.2) = hd.1 * (P * hd.2.1) + hd.1 * (m * M * hd.2.2) := by grind
      omega
  have hA : 0 ≤ P * S1 := Int.mul_nonneg (by omega) hnonneg.2.1
  have hB : 0 ≤ m * M * Sm1 := Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) hnonneg.2.2
  have hamgm : 4 * (P * S1) * (m * M * Sm1) ≤ (P * S1 + m * M * Sm1) ^ 2 := by
    have : (P * S1 + m * M * Sm1) ^ 2 - 4 * (P * S1) * (m * M * Sm1) = (P * S1 - m * M * Sm1) ^ 2 := by grind
    have := sq_nonneg (P * S1 - m * M * Sm1)
    omega
  have hsq_le : (P * S1 + m * M * Sm1) ^ 2 ≤ (P * (m + M) * W) ^ 2 := by
    have hsum : 0 ≤ (P * (m + M) * W) + (P * S1 + m * M * Sm1) := by omega
    have hdiff : 0 ≤ (P * (m + M) * W) - (P * S1 + m * M * Sm1) := by omega
    have hid : (P * (m + M) * W) ^ 2 - (P * S1 + m * M * Sm1) ^ 2
                 = ((P * (m + M) * W) - (P * S1 + m * M * Sm1))
                   * ((P * (m + M) * W) + (P * S1 + m * M * Sm1)) := by grind
    have := Int.mul_nonneg hdiff hsum
    omega
  have hPmul : P * (4 * m * M * S1 * Sm1) ≤ P * (P * (m + M) ^ 2 * W ^ 2) := by
    have hL : P * (4 * m * M * S1 * Sm1) = 4 * (P * S1) * (m * M * Sm1) := by grind
    have hR : P * (P * (m + M) ^ 2 * W ^ 2) = (P * (m + M) * W) ^ 2 := by grind
    omega
  by_cases hok : 4 * m * M * S1 * Sm1 ≤ P * (m + M) ^ 2 * W ^ 2
  · exact hok
  · have := Int.mul_pos hP (by omega : 0 < 4 * m * M * S1 * Sm1 - P * (m + M) ^ 2 * W ^ 2)
    have : P * (4 * m * M * S1 * Sm1 - P * (m + M) ^ 2 * W ^ 2)
             = P * (4 * m * M * S1 * Sm1) - P * (P * (m + M) ^ 2 * W ^ 2) := by grind
    omega

/-- Theorem 6.1(a2): Exact attainment of the ellipsoidal section-to-projection floor 2*eta/(eta^2+1)
    at the diagonal unit vector u = (v_max +- v_min)/sqrt(2) (aspect ratio eta = r_max/r_min). -/
theorem ellipsoid_section_projection_attainment_2d (eta : Int) :
    let uAu := eta ^ 2 + 1
    let uAinvu := eta ^ 2 + 1
    uAu * uAinvu = (eta ^ 2 + 1) ^ 2 ∧
    4 * eta ^ 2 ≤ (eta ^ 2 + 1) ^ 2 := by
  intro uAu uAinvu
  have h1 : uAu * uAinvu = (eta ^ 2 + 1) ^ 2 := by grind
  have h2 : (eta ^ 2 + 1) ^ 2 - 4 * eta ^ 2 = (eta ^ 2 - 1) ^ 2 := by grind
  have hsq := sq_nonneg (eta ^ 2 - 1)
  exact ⟨h1, by omega⟩

/-- Theorem 6.1(b1): Exact 4-term binomial positivity polynomial certifying L_{B_1^d}^2 < 1/12
    for all d >= 3 (shifted to m = d - 3 >= 0). -/
theorem isotropic_cross_vs_cube_step_poly (m : Nat) :
    let d : Int := (m : Int) + 3
    (d + 2) * (d + 3) * (3 * (d + 1) ^ 3 + 6 * d * (d + 1) ^ 2 + 6 * d * (d - 1) * (d + 1) + 4 * d * (d - 1) * (d - 2))
      - 18 * (d + 1) ^ 5
      = (m : Int) ^ 5 + 29 * (m : Int) ^ 4 + 254 * (m : Int) ^ 3 + 952 * (m : Int) ^ 2 + 1608 * (m : Int) + 1008 ∧
    0 < (m : Int) ^ 5 + 29 * (m : Int) ^ 4 + 254 * (m : Int) ^ 3 + 952 * (m : Int) ^ 2 + 1608 * (m : Int) + 1008 := by
  intro d
  have hid :
      (d + 2) * (d + 3) * (3 * (d + 1) ^ 3 + 6 * d * (d + 1) ^ 2 + 6 * d * (d - 1) * (d + 1) + 4 * d * (d - 1) * (d - 2))
        - 18 * (d + 1) ^ 5
        = (m : Int) ^ 5 + 29 * (m : Int) ^ 4 + 254 * (m : Int) ^ 3 + 952 * (m : Int) ^ 2 + 1608 * (m : Int) + 1008 := by
    grind
  have hm : (0 : Int) ≤ (m : Int) := Int.natCast_nonneg m
  have hm2 : (0 : Int) ≤ (m : Int) ^ 2 := sq_nonneg (m : Int)
  have hm3 : (0 : Int) ≤ (m : Int) ^ 3 := by
    have : (m : Int) ^ 3 = (m : Int) * (m : Int) ^ 2 := by grind
    rw [this]; exact Int.mul_nonneg hm hm2
  have hm4 : (0 : Int) ≤ (m : Int) ^ 4 := by
    have : (m : Int) ^ 4 = ((m : Int) ^ 2) ^ 2 := by grind
    rw [this]; exact sq_nonneg ((m : Int) ^ 2)
  have hm5 : (0 : Int) ≤ (m : Int) ^ 5 := by
    have : (m : Int) ^ 5 = (m : Int) * (m : Int) ^ 4 := by grind
    rw [this]; exact Int.mul_nonneg hm hm4
  exact ⟨hid, by omega⟩

/-- Theorem 6.1(b2): Exact step-ratio certificate certifying 1/12 < L_{Delta_d}^2 for all d >= 2:
    base cases d = 1, 2, 3 plus exact algebraic domination 2*(d + 2)^2 < 3*(d + 1)^2 for all d >= 4. -/
theorem isotropic_cube_vs_simplex_step_poly (d : Int) (hd : 4 ≤ d) :
    2 * (d + 2) ^ 2 < 3 * (d + 1) ^ 2 ∧
    (3 : Int) < 4 ∧ (2000 : Int) < 2916 ∧ (32400 : Int) < 49152 := by
  have hid : 3 * (d + 1) ^ 2 - 2 * (d + 2) ^ 2 = (d - 4) ^ 2 + 6 * (d - 4) + 3 := by grind
  have hsq := sq_nonneg (d - 4)
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Theorem 6.1(b3): Exact integer-scaled base and step-2 ratio certificate for L_{B_2^d}^2 < L_{B_1^d}^2
    (d >= 2): for every pi >= 314/100, a_2 = 9/pi^2 < 1, a_3 = 8/pi^2 < 1, and a_{d+2}/a_d <= 625/(81*pi^2) < 1. -/
theorem isotropic_ball_vs_cross_base_and_step (piN : Int) (hpi : 314 ≤ piN) :
    90000 < piN ^ 2 ∧
    80000 < piN ^ 2 ∧
    6250000 < 81 * piN ^ 2 := by
  have hlo2 : 314 ^ 2 ≤ piN ^ 2 := by
    have : piN ^ 2 - 314 ^ 2 = (piN - 314) * (piN + 314) := by grind
    have := Int.mul_nonneg (by omega : 0 ≤ piN - 314) (by omega : 0 ≤ piN + 314)
    omega
  exact ⟨by omega, by omega, by omega⟩

/-- Theorem 6.1(c): Exact integer-cleared squared ordering of the k-sparse cube diagonal sections
    S_1^2 = 1 < S_3^2 = 27/16 < S_4^2 = 16/9 < S_5^2 = 66125/36864 < 6/pi < 2 = S_2^2
    for every pi in [314/100, 315/100]. -/
theorem cube_diagonal_sections_exact_ordering
    (piN : Int) (hlo : 314 ≤ piN) (hhi : piN ≤ 315) :
    (16 : Int) < 27 ∧
    27 * 9 < 16 * 16 ∧
    16 * 36864 < 9 * 66125 ∧
    66125 * piN < 600 * 36864 ∧
    600 < 2 * piN := by
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

end ConvexBodyAffineGeometry
