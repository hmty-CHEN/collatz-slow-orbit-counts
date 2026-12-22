import SlowCounts

/-!
The main theorem, Corollary 2 and Theorem 3 restated with every definition written out: the
map, the first hitting time, the exponents and the threshold. Elaboration of this file
confirms that the library's definitions mean what the README says.
-/

open Real Filter

example {u : ℝ} (hu : 1 < u) (he : u * log u - (u-1) * log (u-1) = log 3) {c α : ℝ}
    (hμ : 2 / log (4/3) ≤ c) (hΓ : c < u / (u * log 2 - log 3))
    (hα : α < 1 - c * (log 2 - binEntropy ((log 2 - 1/c) / log 3))) :
    ∀ A : ℝ, 1 < A → ∀ᶠ X : ℝ in atTop, ∃ t : Finset ℕ, X ^ α ≤ (t.card : ℝ) ∧
      ∀ b ∈ t, X ≤ (b : ℝ) ∧ (b : ℝ) < A * X ∧ Odd b ∧ ¬ 3 ∣ b ∧
        ∃ n : ℕ, ((fun k : ℕ => if k % 2 = 0 then k / 2 else (3 * k + 1) / 2)^[n] b = 1 ∧
            ∀ j < n, (fun k : ℕ => if k % 2 = 0 then k / 2 else (3 * k + 1) / 2)^[j] b ≠ 1) ∧
          c * log (b : ℝ) < (n : ℝ) :=
  Extreme.Sharp.slow_orbit_count hu he hμ hΓ hα

/-- The constant `u` exists and is unique, and the threshold is 41.677... -/
example : ∃! u : ℝ, 1 < u ∧ u * log u - (u-1) * log (u-1) = log 3 :=
  Extreme.existsUnique_critical

example {u : ℝ} (hu : 1 < u) (he : u * log u - (u-1) * log (u-1) = log 3) :
    41.67764765 < u / (u * log 2 - log 3) ∧ u / (u * log 2 - log 3) < 41.67764766 :=
  Extreme.coefficient_bounds hu he

/-- Corollary 2 of the paper, with the number of odd terms written out. -/
example {u : ℝ} (hu : 1 < u) (he : u * log u - (u-1) * log (u-1) = log 3) {α β : ℝ}
    (hα : 1/2 ≤ α) (hαu : α < 1/u)
    (hβ : β < 1 - (log 2 - binEntropy α) / (log 2 - α * log 3)) :
    ∀ A : ℝ, 1 < A → ∀ᶠ X : ℝ in atTop, ∃ t : Finset ℕ, X ^ β ≤ (t.card : ℝ) ∧
      ∀ b ∈ t, X ≤ (b : ℝ) ∧ (b : ℝ) < A * X ∧ Odd b ∧ ¬ 3 ∣ b ∧
        ∃ n : ℕ, ((fun k : ℕ => if k % 2 = 0 then k / 2 else (3 * k + 1) / 2)^[n] b = 1 ∧
            ∀ j < n, (fun k : ℕ => if k % 2 = 0 then k / 2 else (3 * k + 1) / 2)^[j] b ≠ 1) ∧
          α * (n : ℝ) < (((Finset.range n).filter fun j =>
            Odd ((fun k : ℕ => if k % 2 = 0 then k / 2 else (3 * k + 1) / 2)^[j] b)).card : ℝ) :=
  Extreme.Sharp.ones_ratio_count hu he hα hαu hβ

/-- The orbit identity behind it, for a first visit to `1` at time `n`. -/
example {b n : ℕ}
    (h : (fun k : ℕ => if k % 2 = 0 then k / 2 else (3 * k + 1) / 2)^[n] b = 1 ∧
      ∀ j < n, (fun k : ℕ => if k % 2 = 0 then k / 2 else (3 * k + 1) / 2)^[j] b ≠ 1) {m : ℕ}
    (hm : m = ((Finset.range n).filter fun j =>
      Odd ((fun k : ℕ => if k % 2 = 0 then k / 2 else (3 * k + 1) / 2)^[j] b)).card) :
    ∃ R : ℝ, 0 ≤ R ∧ R ≤ log ((m : ℝ) + 1) / 6 ∧
      log (b : ℝ) = n * log 2 - m * log 3 - R :=
  hm ▸ Extreme.Sharp.first_log_eq h

/-- Slow orbits: every class modulo `q`, target `a` prime to three, common time `n`. -/
example {a : ℕ} (ha : ¬ 3 ∣ a)
    {u : ℝ} (hu : 1 < u) (he : u * log u - (u-1) * log (u-1) = log 3) {c α : ℝ}
    (hμ : 2 / log (4/3) ≤ c) (hΓ : c < u / (u * log 2 - log 3))
    (hα : α < 1 - c * (log 2 - binEntropy ((log 2 - 1/c) / log 3))) :
    ∀ A : ℝ, 1 < A → ∀ q h : ℕ, 0 < q → 0 < h → ∀ᶠ X : ℝ in atTop, ∀ e : ℕ,
      ∃ n : ℕ, n % h = e % h ∧ ∀ s : ℕ, ∃ t : Finset ℕ, X ^ α ≤ (t.card : ℝ) ∧
        ∀ b ∈ t, X ≤ (b : ℝ) ∧ (b : ℝ) < A * X ∧ b % q = s % q ∧
          ((fun k : ℕ => if k % 2 = 0 then k / 2 else (3 * k + 1) / 2)^[n] b = a ∧
            ∀ j < n, (fun k : ℕ => if k % 2 = 0 then k / 2 else (3 * k + 1) / 2)^[j] b ≠ a) ∧
          c * log (b : ℝ) < (n : ℝ) :=
  Extreme.Sharp.slow_orbit_count_class ha hu he hμ hΓ hα

/-- Starts prime to six, in any class that contains such a number. -/
example {a : ℕ} (ha : ¬ 3 ∣ a)
    {u : ℝ} (hu : 1 < u) (he : u * log u - (u-1) * log (u-1) = log 3) {c α : ℝ}
    (hμ : 2 / log (4/3) ≤ c) (hΓ : c < u / (u * log 2 - log 3))
    (hα : α < 1 - c * (log 2 - binEntropy ((log 2 - 1/c) / log 3)))
    {q s : ℕ} (hq : 0 < q) (hs : ∃ b₀ : ℕ, b₀ % q = s % q ∧ Nat.gcd b₀ 6 = 1) :
    ∀ A : ℝ, 1 < A → ∀ᶠ X : ℝ in atTop, ∃ t : Finset ℕ, X ^ α ≤ (t.card : ℝ) ∧
      ∀ b ∈ t, X ≤ (b : ℝ) ∧ (b : ℝ) < A * X ∧ b % q = s % q ∧ Odd b ∧ ¬ 3 ∣ b ∧
        ∃ n : ℕ, ((fun k : ℕ => if k % 2 = 0 then k / 2 else (3 * k + 1) / 2)^[n] b = a ∧
            ∀ j < n, (fun k : ℕ => if k % 2 = 0 then k / 2 else (3 * k + 1) / 2)^[j] b ≠ a) ∧
          c * log (b : ℝ) < (n : ℝ) :=
  Extreme.Sharp.slow_orbit_count_unit_class ha hu he hμ hΓ hα hq hs

/-- The published theorem `slow_orbit_count` is the case `a = q = 1`. -/
example {u : ℝ} (hu : 1 < u) (he : Extreme.G u = log 3) {c α : ℝ}
    (hμ : 2 / log (4/3) ≤ c) (hΓ : c < u / (u * log 2 - log 3))
    (hα : α < Extreme.Sharp.exponent c) :
    ∀ A : ℝ, 1 < A → ∀ᶠ X : ℝ in atTop, ∃ t : Finset ℕ,
      X ^ α ≤ (t.card : ℝ) ∧ ∀ b ∈ t, X ≤ (b : ℝ) ∧ (b : ℝ) < A * X ∧
        Odd b ∧ ¬ 3 ∣ b ∧ ∃ n : ℕ, Extreme.First b 1 n ∧ c * log (b : ℝ) < (n : ℝ) := by
  intro A hA
  filter_upwards [Extreme.Sharp.slow_orbit_count_unit_class (a := 1) (q := 1) (s := 1)
    (by decide) hu he hμ hΓ hα one_pos ⟨1, rfl, by decide⟩ A hA] with X ⟨t, ht, hb⟩
  exact ⟨t, ht, fun b h => ⟨(hb b h).1, (hb b h).2.1, (hb b h).2.2.2⟩⟩

/-- The proportion of odd terms: every class modulo `q`, target `a` prime to three. -/
example {a : ℕ} (ha : ¬ 3 ∣ a)
    {u : ℝ} (hu : 1 < u) (he : u * log u - (u-1) * log (u-1) = log 3) {α β : ℝ}
    (hα : 1/2 ≤ α) (hαu : α < 1/u)
    (hβ : β < 1 - (log 2 - binEntropy α) / (log 2 - α * log 3)) :
    ∀ A : ℝ, 1 < A → ∀ q h : ℕ, 0 < q → 0 < h → ∀ᶠ X : ℝ in atTop, ∀ e : ℕ,
      ∃ n : ℕ, n % h = e % h ∧ ∀ s : ℕ, ∃ t : Finset ℕ, X ^ β ≤ (t.card : ℝ) ∧
        ∀ b ∈ t, X ≤ (b : ℝ) ∧ (b : ℝ) < A * X ∧ b % q = s % q ∧
          ((fun k : ℕ => if k % 2 = 0 then k / 2 else (3 * k + 1) / 2)^[n] b = a ∧
            ∀ j < n, (fun k : ℕ => if k % 2 = 0 then k / 2 else (3 * k + 1) / 2)^[j] b ≠ a) ∧
          α * (n : ℝ) < (((Finset.range n).filter fun j =>
            Odd ((fun k : ℕ => if k % 2 = 0 then k / 2 else (3 * k + 1) / 2)^[j] b)).card : ℝ) :=
  Extreme.Sharp.ones_ratio_count_class ha hu he hα hαu hβ

/-- Why `¬ 3 ∣ a` is needed. -/
example {a : ℕ} (ha : 3 ∣ a) {n b : ℕ}
    (h : (fun k : ℕ => if k % 2 = 0 then k / 2 else (3 * k + 1) / 2)^[n] b = a) :
    b = 2 ^ n * a :=
  Extreme.Sharp.eq_two_pow_mul_of_iterate ha h

#print axioms Extreme.Sharp.uniform_reserve
#print axioms Extreme.Sharp.count_of_gap
#print axioms Extreme.Sharp.slow_orbit_count
#print axioms Extreme.Sharp.count_at_765
#print axioms Extreme.Sharp.first_log_eq
#print axioms Extreme.Sharp.ones_ratio_count
#print axioms Extreme.Sharp.slow_orbit_count_class
#print axioms Extreme.Sharp.slow_orbit_count_unit_class
#print axioms Extreme.Sharp.ones_ratio_count_class
#print axioms Extreme.Sharp.eq_two_pow_mul_of_iterate
