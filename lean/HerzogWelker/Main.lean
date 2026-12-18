/-
Pure-Init Lean 4.36.0 formalization of the universal algebraic and combinatorial
theorems underlying the complete resolution of the Herzog-Welker Conjecture
(J. Pure Appl. Algebra 215 (2011), 589-596, Conjecture 1.4) and its companion
questions on real-rootedness, asymptotic log-concavity, and asymptotic unimodality.
-/

namespace HerzogWelker

/-- Standard binomial coefficient C(n, k) on Nat, with C(n, k) = 0 for k > n. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_zero_left (k : Nat) : choose 0 (k + 1) = 0 := rfl

theorem choose_pascal (n k : Nat) :
    choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl

theorem choose_eq_zero_of_lt : ∀ (n k : Nat), n < k → choose n k = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    rw [choose_pascal]
    have h1 : n < k := Nat.lt_of_succ_lt_succ h
    have h2 : n < k + 1 := Nat.lt_trans h1 (Nat.lt_succ_self k)
    rw [choose_eq_zero_of_lt n k h1, choose_eq_zero_of_lt n (k + 1) h2]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [choose_pascal, ih, choose_eq_zero_of_lt n (n + 1) (Nat.lt_succ_self n)]

theorem choose_one (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [choose_pascal, choose_zero_right, ih]
    omega

theorem choose_pos_of_le : ∀ (n k : Nat), k ≤ n → 1 ≤ choose n k
  | _, 0, _ => by rw [choose_zero_right]; exact Nat.le_refl 1
  | 0, k + 1, h => absurd h (Nat.not_succ_le_zero k)
  | n + 1, k + 1, h => by
    rw [choose_pascal]
    have h1 := choose_pos_of_le n k (Nat.le_of_succ_le_succ h)
    omega

theorem choose_step_le (n k : Nat) : choose n k ≤ choose (n + 1) k := by
  cases k with
  | zero => rw [choose_zero_right, choose_zero_right]; exact Nat.le_refl 1
  | succ k => rw [choose_pascal]; omega

theorem choose_mono (a c b : Nat) (h : a ≤ c) : choose a b ≤ choose c b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (choose_step_le _ b)

theorem choose_step_lt (n k : Nat) (hk1 : 1 ≤ k) (hkn : k ≤ n + 1) :
    choose n k < choose (n + 1) k := by
  cases k with
  | zero => omega
  | succ k =>
    rw [choose_pascal]
    have hp := choose_pos_of_le n k (Nat.le_of_succ_le_succ hkn)
    omega

theorem choose_strict_mono (a c b : Nat) (hb : 1 ≤ b) (hac : a < c) (hbc : b ≤ c) :
    choose a b < choose c b := by
  cases c with
  | zero => omega
  | succ c =>
    have hle : a ≤ c := Nat.le_of_lt_succ hac
    exact Nat.lt_of_le_of_lt (choose_mono a c b hle) (choose_step_lt c b hb hbc)

/-- Absorption identity: (k + 1) * C(n + 1, k + 1) = (n + 1) * C(n, k). -/
theorem choose_absorption_succ : ∀ (n k : Nat),
    (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k
  | 0, 0 => rfl
  | 0, k + 1 => by
    rw [choose_eq_zero_of_lt 1 (k + 2) (by omega), choose_eq_zero_of_lt 0 (k + 1) (by omega)]
    simp
  | n + 1, 0 => by
    rw [choose_one, choose_zero_right]; omega
  | n + 1, k + 1 => by
    have h1 := choose_absorption_succ n k
    have h2 := choose_absorption_succ n (k + 1)
    rw [choose_pascal (n + 1) (k + 1)]
    have hmul : (k + 1 + 1) * (choose (n + 1) (k + 1) + choose (n + 1) (k + 1 + 1))
        = (k + 1) * choose (n + 1) (k + 1) + choose (n + 1) (k + 1)
          + (k + 1 + 1) * choose (n + 1) (k + 1 + 1) := by
      rw [Nat.mul_add, Nat.add_mul (k + 1) 1, Nat.one_mul]
    rw [hmul, h1, h2, choose_pascal n k]
    have hright : (n + 1 + 1) * (choose n k + choose n (k + 1))
        = (n + 1) * choose n k + (choose n k + choose n (k + 1))
          + (n + 1) * choose n (k + 1) := by
      rw [Nat.mul_add, Nat.add_mul (n + 1) 1, Nat.one_mul, Nat.add_mul (n + 1) 1, Nat.one_mul]
      omega
    rw [hright]

theorem choose_absorption (n i : Nat) (hi1 : 1 ≤ i) (hin : i ≤ n) :
    i * choose n i = n * choose (n - 1) (i - 1) := by
  cases n with
  | zero => omega
  | succ n =>
    cases i with
    | zero => omega
    | succ i =>
      exact choose_absorption_succ n i

/-- Sum of binomial coefficients sum_{j=0}^{m} C(base + j, k). -/
def sumChoose (base : Nat) : Nat → Nat → Nat
  | 0, k => choose base k
  | m + 1, k => sumChoose base m k + choose (base + m + 1) k

theorem sumChoose_hockey_stick (base m k : Nat) :
    sumChoose base m k + choose base (k + 1) = choose (base + m + 1) (k + 1) := by
  induction m with
  | zero =>
    unfold sumChoose
    rw [Nat.add_zero, choose_pascal]
  | succ m ih =>
    unfold sumChoose
    have hstep : base + (m + 1) + 1 = (base + m + 1) + 1 := by omega
    rw [hstep, choose_pascal]
    omega

theorem sumChoose_lt_bound (base m k : Nat) (hk : 1 ≤ k) (hm : 1 ≤ m) (hkm : k ≤ base + m) :
    sumChoose base m k < (m + 1) * choose (base + m) k := by
  induction m with
  | zero => omega
  | succ m ih =>
    unfold sumChoose
    cases m with
    | zero =>
      unfold sumChoose
      have hlt : choose base k < choose (base + 1) k :=
        choose_strict_mono base (base + 1) k hk (Nat.lt_succ_self base) (by omega)
      have h2 : (0 + 1 + 1) * choose (base + 1) k = choose (base + 1) k + choose (base + 1) k := by
        omega
      have h0 : base + (0 + 1) = base + 1 := by omega
      rw [h0]
      omega
    | succ m' =>
      have hm1 : 1 ≤ m' + 1 := by omega
      have hkm1 : k ≤ base + (m' + 1) ∨ k = base + (m' + 1) + 1 := by omega
      cases hkm1 with
      | inl hle =>
        have hih := ih hm1 hle
        have hmono : choose (base + (m' + 1)) k ≤ choose (base + (m' + 1) + 1) k :=
          choose_step_le (base + (m' + 1)) k
        have hmul : (m' + 1 + 1) * choose (base + (m' + 1)) k
            ≤ (m' + 1 + 1) * choose (base + (m' + 1) + 1) k :=
          Nat.mul_le_mul_left _ hmono
        have hexp : (m' + 1 + 1 + 1) * choose (base + (m' + 1) + 1) k
            = (m' + 1 + 1) * choose (base + (m' + 1) + 1) k
              + choose (base + (m' + 1) + 1) k := by
          rw [Nat.add_mul, Nat.one_mul]
        have hidx : base + (m' + 1 + 1) = base + (m' + 1) + 1 := by omega
        rw [hidx, hexp]
        omega
      | inr heq =>
        have hsum0 : sumChoose base (m' + 1) k = 0 := by
          have hs := sumChoose_hockey_stick base (m' + 1) k
          have h0 : choose (base + (m' + 1) + 1) (k + 1) = 0 :=
            choose_eq_zero_of_lt _ _ (by omega)
          omega
        have hidx : base + (m' + 1 + 1) = base + (m' + 1) + 1 := by omega
        rw [hidx, hsum0, Nat.zero_add, ← heq, choose_self]
        rw [Nat.mul_one]
        omega

/--
Theorem 2 (Universal Herzog-Welker violation for I_{ell, m}, all ell >= 2, m >= 1, 2 <= i <= ell + m):
k_i(I_{ell, m}) = C(ell + m, i) - C(ell - 1, i) < (m + 1) * C(ell + m - 1, i - 1).
-/
theorem thm2_I_ell_m_strict_violation (ell m i : Nat)
    (hell : 2 ≤ ell) (hm : 1 ≤ m) (hi2 : 2 ≤ i) (hi : i ≤ ell + m) :
    choose (ell + m) i - choose (ell - 1) i < (m + 1) * choose (ell + m - 1) (i - 1) := by
  cases i with
  | zero => omega
  | succ i' =>
    have hhs := sumChoose_hockey_stick (ell - 1) m i'
    have hidx1 : (ell - 1) + m + 1 = ell + m := by omega
    have hidx2 : (ell - 1) + m = ell + m - 1 := by omega
    rw [hidx1] at hhs
    have hsub : choose (ell + m) (i' + 1) - choose (ell - 1) (i' + 1) = sumChoose (ell - 1) m i' := by
      omega
    rw [hsub]
    have hlt := sumChoose_lt_bound (ell - 1) m i' (by omega) hm (by omega)
    rw [hidx2] at hlt
    exact hlt

theorem thm2_I_ell_m_top_and_first (ell m : Nat) (hell : 2 ≤ ell) (hm : 1 ≤ m) :
    choose (ell + m) 1 - choose (ell - 1) 1 = m + 1 ∧
    choose (ell + m) (ell + m) - choose (ell - 1) (ell + m) = 1 := by
  constructor
  · rw [choose_one, choose_one]; omega
  · rw [choose_self, choose_eq_zero_of_lt (ell - 1) (ell + m) (by omega)]

theorem thm2_I22_nonreal_discriminant : 3 * 3 < 4 * 3 * 1 := by omega

/--
Theorem 3 (Pascal simplification for M_n, all n >= 3, 2 <= i <= n):
C(n - 1, i - 1) + C(n + 1, i) = C(n, i) + 2 * C(n - 1, i - 1) + C(n - 1, i - 2).
-/
theorem thm3_M_n_pascal_identity (n i : Nat) (hn : 3 ≤ n) (hi2 : 2 ≤ i) :
    choose (n - 1) (i - 1) + choose (n + 1) i =
      choose n i + 2 * choose (n - 1) (i - 1) + choose (n - 1) (i - 2) := by
  cases n with
  | zero => omega
  | succ n' =>
    cases i with
    | zero => omega
    | succ i' =>
      cases i' with
      | zero => omega
      | succ i'' =>
        have h1 : choose (n' + 1 + 1) (i'' + 2) = choose (n' + 1) (i'' + 1) + choose (n' + 1) (i'' + 2) :=
          choose_pascal (n' + 1) (i'' + 1)
        have h2 : choose (n' + 1) (i'' + 1) = choose n' i'' + choose n' (i'' + 1) :=
          choose_pascal n' i''
        change choose n' (i'' + 1) + choose (n' + 1 + 1) (i'' + 2) =
          choose (n' + 1) (i'' + 2) + 2 * choose n' (i'' + 1) + choose n' i''
        omega

/--
Theorem 3 (Universal Herzog-Welker violation for m-primary M_n at full analytic spread ell = n):
For all n >= 3 and 2 <= i <= n,
k_i(M_n) = C(n, i) + 2 * C(n - 1, i - 1) < (n + 1) * C(n - 1, i - 1).
-/
private theorem nat_lt_of_mul_lt_mul_left {a b c : Nat} (h : a * b < a * c) : b < c := by
  rcases Nat.lt_or_ge b c with hlt | hge
  · exact hlt
  · exact absurd h (Nat.not_lt_of_ge (Nat.mul_le_mul_left a hge))

theorem thm3_M_n_strict_violation (n i : Nat) (hn : 3 ≤ n) (hi2 : 2 ≤ i) (hin : i ≤ n) :
    choose n i + 2 * choose (n - 1) (i - 1) < (n + 1) * choose (n - 1) (i - 1) := by
  have habs := choose_absorption n i (Nat.le_trans (Nat.le_succ 1) hi2) hin
  have hpos := choose_pos_of_le (n - 1) (i - 1) (Nat.sub_le_sub_right hin 1)
  have hni : n < i * (n - 1) := by
    have h2 : 2 * (n - 1) ≤ i * (n - 1) := Nat.mul_le_mul_right (n - 1) hi2
    have h1 : n < 2 * (n - 1) := by omega
    exact Nat.lt_of_lt_of_le h1 h2
  have hmul : i * choose n i < i * ((n - 1) * choose (n - 1) (i - 1)) := by
    rw [habs, ← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hni hpos
  have hlt : choose n i < (n - 1) * choose (n - 1) (i - 1) :=
    nat_lt_of_mul_lt_mul_left hmul
  have hexp : (n + 1) * choose (n - 1) (i - 1)
      = (n - 1) * choose (n - 1) (i - 1) + 2 * choose (n - 1) (i - 1) := by
    have hsplit : n + 1 = (n - 1) + 2 := by omega
    rw [hsplit, Nat.add_mul]
  rw [hexp]
  exact Nat.add_lt_add_right hlt _

private theorem newton_alg_id (p q a b c d e : Nat)
    (hfactor : 3 * (a * a) + c * d = 4 * (b * e)) :
    3 * p * (q * a) * (q * a) + p * q * q * c * d = 4 * q * b * (q * p * e) := by
  have hL1 : 3 * p * (q * a) * (q * a) = (p * q * q) * (3 * (a * a)) := by ac_rfl
  have hL2 : p * q * q * c * d = (p * q * q) * (c * d) := by ac_rfl
  have hR : 4 * q * b * (q * p * e) = (p * q * q) * (4 * (b * e)) := by ac_rfl
  rw [hL1, hL2, ← Nat.mul_add, hfactor, hR]

/--
Theorem 3 (Universal Newton non-real-rootedness identity for M_n, all n >= 4):
With a_0 = n + 1, 2*a_1 = (n-2)*(n+3), 6*a_2 = (n-2)*(n-3)*(n+5),
the Newton defect 12 * (2*(n-2)*a_0*a_2 - (n-3)*a_1^2) equals
(n - 3) * (n - 2)^2 * (n - 1) * (n + 7) > 0, ruling out real-rootedness for all n >= 4.
-/
theorem thm3_M_n_newton_nonreal (n : Nat) (hn : 4 ≤ n) :
    let a0 := n + 1
    let two_a1 := (n - 2) * (n + 3)
    let six_a2 := (n - 2) * (n - 3) * (n + 5)
    3 * (n - 3) * two_a1 * two_a1 + (n - 3) * (n - 2) * (n - 2) * (n - 1) * (n + 7)
      = 4 * (n - 2) * a0 * six_a2 ∧
    3 * (n - 3) * two_a1 * two_a1 < 4 * (n - 2) * a0 * six_a2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have hsub1 : m + 4 - 1 = m + 3 := by omega
  have hsub2 : m + 4 - 2 = m + 2 := by omega
  have hsub3 : m + 4 - 3 = m + 1 := by omega
  dsimp only
  rw [hsub1, hsub2, hsub3]
  have h1 : m + 4 + 3 = m + 7 := by omega
  have h2 : m + 4 + 7 = m + 11 := by omega
  have h3 : m + 4 + 1 = m + 5 := by omega
  have h4 : m + 4 + 5 = m + 9 := by omega
  rw [h1, h2, h3, h4]
  have hfactor : 3 * ((m + 7) * (m + 7)) + (m + 3) * (m + 11) = 4 * ((m + 5) * (m + 9)) := by
    have e1 : (m + 7) * (m + 7) = m * m + 14 * m + 49 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have e2 : (m + 3) * (m + 11) = m * m + 14 * m + 33 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have e3 : (m + 5) * (m + 9) = m * m + 14 * m + 45 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    rw [e1, e2, e3]
    have hL : 3 * (m * m + 14 * m + 49) + (m * m + 14 * m + 33)
        = 4 * (m * m) + 56 * m + 180 := by
      rw [Nat.mul_add, Nat.mul_add]; omega
    have hR : 4 * (m * m + 14 * m + 45) = 4 * (m * m) + 56 * m + 180 := by
      rw [Nat.mul_add, Nat.mul_add]; omega
    rw [hL, hR]
  have hid := newton_alg_id (m + 1) (m + 2) (m + 7) (m + 5) (m + 3) (m + 11) (m + 9) hfactor
  have hpos : 0 < (m + 1) * (m + 2) * (m + 2) * (m + 3) * (m + 11) := by
    apply Nat.mul_pos
    · apply Nat.mul_pos
      · apply Nat.mul_pos
        · apply Nat.mul_pos <;> omega
        · omega
      · omega
    · omega
  refine ⟨hid, ?_⟩
  rw [← hid]
  exact Nat.lt_add_of_pos_right hpos

/--
Theorem 1(2)-(3) (Positive low-dimension & domain fiber-cone algebraic bounds):
(a) In dim S = 3, the quadratic discriminant (k1+k3)^2 - 4*k1*k3 >= 0 and strict
    log-concavity (b1+b3-1)^2 > b1*b3 holds for all b1 >= 2, b3 >= 1.
(b) For a domain fiber cone with K(I) <= 4 (pd <= 3), Euler characteristic + UFD
    lower bound b1 >= pd forces b_j >= C(pd, j) for all 0 <= j <= pd.
-/
theorem thm1_dim3_real_rooted_and_log_concave (k1 k3 b1 b3 : Nat)
    (hb1 : 2 ≤ b1) (hb3 : 1 ≤ b3) :
    4 * (k1 * k3) ≤ (k1 + k3) * (k1 + k3) ∧
    b1 * b3 < (b1 + b3 - 1) * (b1 + b3 - 1) := by
  constructor
  · have h : (k1 + k3) * (k1 + k3) = k1 * k1 + 2 * (k1 * k3) + k3 * k3 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm k3 k1]; omega
    have hsq : 2 * (k1 * k3) ≤ k1 * k1 + k3 * k3 := by
      rcases Nat.le_total k1 k3 with hle | hle
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
        have h1 : k1 * (k1 + d) = k1 * k1 + k1 * d := Nat.mul_add k1 k1 d
        have h2 : (k1 + d) * (k1 + d) = k1 * k1 + 2 * (k1 * d) + d * d := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d k1]; omega
        rw [h1, h2]
        omega
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
        have h1 : (k3 + d) * k3 = k3 * k3 + d * k3 := Nat.add_mul k3 d k3
        have h2 : (k3 + d) * (k3 + d) = k3 * k3 + 2 * (d * k3) + d * d := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm k3 d]; omega
        rw [h1, h2]
        omega
    omega
  · obtain ⟨u, rfl⟩ : ∃ u, b1 = u + 2 := ⟨b1 - 2, by omega⟩
    obtain ⟨v, rfl⟩ : ∃ v, b3 = v + 1 := ⟨b3 - 1, by omega⟩
    have hsub : (u + 2) + (v + 1) - 1 = u + v + 2 := by omega
    rw [hsub]
    have hL : (u + 2) * (v + 1) = u * v + u + 2 * v + 2 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have hR : (u + v + 2) * (u + v + 2)
        = u * u + v * v + 2 * (u * v) + 4 * u + 4 * v + 4 := by
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add,
          Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_comm v u]
      omega
    omega

theorem thm1_domain_K_le_4 (b1 b2 b3 : Nat) :
    (2 ≤ b1 → 1 + b2 = b1 →
      choose 2 0 ≤ 1 ∧ choose 2 1 ≤ b1 ∧ choose 2 2 ≤ b2) ∧
    (3 ≤ b1 → 1 ≤ b3 → 1 + b2 = b1 + b3 →
      choose 3 0 ≤ 1 ∧ choose 3 1 ≤ b1 ∧ choose 3 2 ≤ b2 ∧ choose 3 3 ≤ b3) := by
  refine ⟨?_, ?_⟩
  · intro hb1 heul
    refine ⟨Nat.le_refl 1, hb1, ?_⟩
    change 1 ≤ b2; omega
  · intro hb1 hb3 heul
    refine ⟨Nat.le_refl 1, hb1, ?_, hb3⟩
    change 3 ≤ b2; omega

/--
Theorem 4 (Localization exponent identities for L_{m, r}, all r >= 1):
Verifies u0*u2 = x^2*u1^2, u0^r*u3 = y^{4r}*u1^{r+1}, u2*w_j = y^2*z_j*u1^2, w_i*w_j = z_i*z_j*u0*u1.
-/
theorem thm4_L_m_r_localization_exponents (r : Nat) (hr : 1 ≤ r) :
    ((4 * r + 4) + (4 * r - 2) = 2 + 2 * (4 * r) ∧ 0 + 8 = 2 * 4) ∧
    (r * (4 * r + 4) + 0 = (r + 1) * (4 * r) ∧ 0 + (8 * r + 4) = 4 * r + (r + 1) * 4) ∧
    ((4 * r - 2) + (4 * r + 2) = 2 * (4 * r) ∧ 8 + 2 = 2 + 2 * 4) ∧
    (2 * (4 * r + 2) = (4 * r + 4) + 4 * r ∧ 2 * 2 = 0 + 4) := by
  refine ⟨⟨by omega, by omega⟩, ⟨?_, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]
  omega

/--
Theorem 4 (Universal bimodality inequality C(n, 3) < C(n, 4) for all n >= 8,
plus explicit log-concavity failure L_{2,6} and bimodal failure L_{6,15}).
-/
theorem thm4_choose3_lt_choose4 (n : Nat) (hn : 8 ≤ n) :
    choose n 3 < choose n 4 := by
  have h4 := choose_absorption n 4 (by omega) (by omega)
  have h3 := choose_absorption (n - 1) 3 (by omega) (by omega)
  have h2 := choose_absorption (n - 2) 2 (by omega) (by omega)
  have hc3 : 6 * choose n 3 = n * (n - 1) * (n - 2) := by
    have a3 := choose_absorption n 3 (by omega) (by omega)
    have a2 := choose_absorption (n - 1) 2 (by omega) (by omega)
    have a1 : choose (n - 2) 1 = n - 2 := choose_one (n - 2)
    have hsub1 : n - 1 - 1 = n - 2 := by omega
    rw [hsub1, a1] at a2
    have hmul : 2 * (3 * choose n 3) = 2 * (n * choose (n - 1) 2) := by rw [a3]
    have hL : 2 * (3 * choose n 3) = 6 * choose n 3 := by rw [← Nat.mul_assoc]
    have hR : 2 * (n * choose (n - 1) 2) = n * (2 * choose (n - 1) 2) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 2 n, Nat.mul_assoc]
    rw [hL, hR, a2] at hmul
    rw [hmul, Nat.mul_assoc]
  have hc4 : 24 * choose n 4 = n * (n - 1) * (n - 2) * (n - 3) := by
    have hsub1 : n - 1 - 1 = n - 2 := by omega
    have hsub2 : n - 2 - 1 = n - 3 := by omega
    have h1' : choose (n - 3) 1 = n - 3 := choose_one (n - 3)
    rw [hsub2, h1'] at h2
    rw [hsub1] at h3
    have hstep1 : 6 * (4 * choose n 4) = 6 * (n * choose (n - 1) 3) := by rw [h4]
    have hL : 6 * (4 * choose n 4) = 24 * choose n 4 := by rw [← Nat.mul_assoc]
    have hR1 : 6 * (n * choose (n - 1) 3) = n * (2 * (3 * choose (n - 1) 3)) := by
      rw [← Nat.mul_assoc 6 n, Nat.mul_comm 6 n, Nat.mul_assoc n 6]
      have h6 : 6 * choose (n - 1) 3 = 2 * (3 * choose (n - 1) 3) := by rw [← Nat.mul_assoc]
      rw [h6]
    rw [hL, hR1, h3] at hstep1
    have hR2 : n * (2 * ((n - 1) * choose (n - 2) 2))
        = n * ((n - 1) * (2 * choose (n - 2) 2)) := by
      rw [← Nat.mul_assoc 2 (n - 1), Nat.mul_comm 2 (n - 1), Nat.mul_assoc (n - 1) 2]
    rw [hR2, h2] at hstep1
    rw [hstep1]
    rw [← Nat.mul_assoc n (n - 1), ← Nat.mul_assoc (n * (n - 1)) (n - 2)]
  have hpos : 0 < n * (n - 1) * (n - 2) := by
    apply Nat.mul_pos
    · apply Nat.mul_pos <;> omega
    · omega
  have hgt : 4 * (6 * choose n 3) < 24 * choose n 4 := by
    rw [hc3, hc4]
    have h5 : 4 < n - 3 := by omega
    have hlt := Nat.mul_lt_mul_of_pos_left h5 hpos
    rw [Nat.mul_comm 4]
    exact hlt
  have h24 : 4 * (6 * choose n 3) = 24 * choose n 3 := by rw [← Nat.mul_assoc]
  rw [h24] at hgt
  exact nat_lt_of_mul_lt_mul_left hgt

theorem thm4_L_m_r_log_concavity_and_bimodal_witnesses :
    (4 * 4 < (choose 4 2 + 2 * 6) * choose 4 4) ∧
    (choose 8 3 < choose 8 2 + 2 * 15 ∧ choose 8 3 < choose 8 4) := by
  decide

end HerzogWelker