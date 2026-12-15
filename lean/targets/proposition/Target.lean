import Mathlib

def wishpool_target_prop : Prop := (
∀ J : ℕ, ∃ x : ℕ,
  ∃ k : Fin J → ℕ,
  ∃ n : (i : Fin J) → Fin (k i) → ℕ,
  ∃ a : (i : Fin J) → Fin (k i) → ℤ,
    (∀ (i : Fin J) (r : Fin (k i)), 1 < n i r ∧ n i r < x) ∧
    (∀ (i : Fin J) (r s : Fin (k i)), r < s → n i r < n i s) ∧
    (∀ (i i' : Fin J), i ≠ i' →
      ∀ (r : Fin (k i)) (s : Fin (k i')), n i r ≠ n i' s) ∧
    (∀ (i : Fin J) (z : ℤ),
      ∃ r : Fin (k i), (n i r : ℤ) ∣ (z - a i r))
)
