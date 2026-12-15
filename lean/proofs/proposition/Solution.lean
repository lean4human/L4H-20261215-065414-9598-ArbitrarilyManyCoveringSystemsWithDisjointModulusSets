import Target
import CoverSieve.NoncoverageCapstone2

/-- A finite distinct covering system with residues given as integers. -/
def IsDistinctCover (C : Finset (ℤ × ℕ)) : Prop :=
  (∀ p ∈ C, 2 ≤ p.2) ∧
  (C : Set (ℤ × ℕ)).Pairwise (fun p q => p.2 ≠ q.2) ∧
  ∀ z : ℤ, ∃ p ∈ C, (p.2 : ℤ) ∣ (z - p.1)

/-- A uniform least-modulus bound B bounds the number of disjoint systems by B - 1. -/
theorem disjointCoverCount_le
    {B J : ℕ} {k : Fin J → ℕ}
    (hB : ∀ C, IsDistinctCover C → ∃ p ∈ C, p.2 ≤ B)
    (n : (i : Fin J) → Fin (k i) → ℕ) (a : (i : Fin J) → Fin (k i) → ℤ)
    (hpos : ∀ i r, 1 < n i r)
    (hinc : ∀ i r s, r < s → n i r < n i s)
    (hdis : ∀ i i', i ≠ i' → ∀ r s, n i r ≠ n i' s)
    (hcover : ∀ i z, ∃ r, (n i r : ℤ) ∣ (z - a i r)) :
    J ≤ B - 1 := by
  classical
  have hsmall (i : Fin J) : ∃ r, n i r ≤ B := by
    let pair : Fin (k i) → ℤ × ℕ := fun r => (a i r, n i r)
    let C := Finset.univ.image pair
    have hC : IsDistinctCover C := by
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hp
        exact hpos i r
      · intro p hp q hq hpq
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hq
        have hrs : r ≠ s := fun h => hpq (congrArg pair h)
        rcases lt_or_gt_of_ne hrs with h | h
        · exact ne_of_lt (hinc i r s h)
        · exact ne_of_gt (hinc i s r h)
      · intro z
        obtain ⟨r, hr⟩ := hcover i z
        exact ⟨pair r, Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩, hr⟩
    obtain ⟨p, hp, hpB⟩ := hB C hC
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨r, hpB⟩
  choose r hr using hsmall
  let boundedModulus (i : Fin J) : Fin (B - 1) :=
    ⟨n i (r i) - 2, by have := hpos i (r i); have := hr i; omega⟩
  have hinj : Function.Injective boundedModulus := by
    intro i i' heq
    by_contra hne
    have hmod := hdis i i' hne (r i) (r i')
    have hval := congrArg Fin.val heq
    change n i (r i) - 2 = n i' (r i') - 2 at hval
    have hi := hpos i (r i)
    have hi' := hpos i' (r i')
    omega
  simpa using Fintype.card_le_of_injective boundedModulus hinj

theorem hough_bound_refutes_target {B : ℕ}
    (hB : ∀ C, IsDistinctCover C → ∃ p ∈ C, p.2 ≤ B) :
    ¬ wishpool_target_prop := by
  intro h
  obtain ⟨x, k, n, a, hbounds, hinc, hdis, hcover⟩ := h (B + 1)
  have hcount := disjointCoverCount_le hB n a (fun i r => (hbounds i r).1) hinc hdis hcover
  omega

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  obtain ⟨B, hB⟩ := Erdos2.FiniteIndex.uniformNumericalBound_of_finiteSetNoncovering
    Erdos2.Noncoverage.finiteSetNoncoveringBound
  apply hough_bound_refutes_target (B := B)
  intro C hC
  have hinj : Function.Injective (fun p : {p // p ∈ C} => p.val.2) := by
    intro p q hpq
    by_contra hne
    exact hC.2.1 p.property q.property (fun h => hne (Subtype.ext h)) hpq
  have hpos (p : {p // p ∈ C}) : 0 < p.val.2 :=
    lt_of_lt_of_le (by decide) (hC.1 p.val p.property)
  have hcover (z : ℤ) : ∃ p : {p // p ∈ C}, Int.ModEq (p.val.2 : ℤ) p.val.1 z := by
    obtain ⟨p, hp, hz⟩ := hC.2.2 z
    exact ⟨⟨p, hp⟩, Int.modEq_iff_dvd.mpr hz⟩
  obtain ⟨p, hp⟩ := hB (fun p : {p // p ∈ C} => p.val.2)
    (fun p => p.val.1) hinj hpos hcover
  exact ⟨p.val, p.property, hp⟩
