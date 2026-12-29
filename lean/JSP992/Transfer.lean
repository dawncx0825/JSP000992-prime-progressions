import JSP992.Definitions

/-!
# A compactness argument for long finite arithmetic progressions

Pull a coloring back along longer and longer progressions. Take the eventual
color at each coordinate along a single ultrafilter refining the tail filter.
Any finite monochromatic pattern for this new coloring occurs in one of the
original progressions. The starts of the resulting copies can be required to
exceed an arbitrary bound.
-/

open Filter

namespace JSP992

/-- All positions of a given finite shape can be sampled in the same row.
The auxiliary shift by the row number pushes the selected copy to infinity. -/
theorem transfer {A : Set ℕ}
    (h : ∀ n : ℕ, ∃ x d : ℕ, 0 < d ∧ ∀ t < n, x + d * t ∈ A)
    {κ : Type} [Finite κ] (c : ℤ → κ) (S : Finset ℕ) (B : ℕ) :
    ∃ x d : ℕ, B < x ∧ 0 < d ∧ ∃ γ : κ, ∀ t ∈ S,
      x + d * t ∈ A ∧ c (↑(x + d * t : ℕ)) = γ := by
  classical
  choose x d hd hx using h
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  let rows (n i : ℕ) := x (2*n) + d (2*n) * (n+i)
  have select (i : ℕ) : ∃ z : κ, ∀ᶠ n in U, c (rows n i) = z := by
    apply Ultrafilter.eventually_exists_iff.mp
    exact Eventually.of_forall fun n => ⟨_, rfl⟩
  choose shadow hshadow using select
  obtain ⟨a, ha, b, γ, hmono⟩ := Combinatorics.exists_mono_homothetic_copy S shadow
  have same : ∀ᶠ n in U, ∀ t ∈ S, a * t + b < n ∧ c (rows n (a*t+b)) = γ := by
    apply (Filter.eventually_all_finset S).mpr
    intro t ht
    have hbound : ∀ᶠ n in U, a * t + b < n :=
      (eventually_gt_atTop (a * t + b)).filter_mono (Ultrafilter.of_le atTop)
    have hm : shadow (a * t + b) = γ := by simpa using hmono t ht
    exact hbound.and ((hshadow _).mono fun _ h' => h'.trans hm)
  have hlarge : ∀ᶠ n in U, B < n :=
    (eventually_gt_atTop B).filter_mono (Ultrafilter.of_le atTop)
  obtain ⟨n, hn, hrow⟩ := (hlarge.and same).exists
  refine ⟨rows n b, d (2*n) * a, ?_, Nat.mul_pos (hd _) ha, γ, ?_⟩
  · have hmul : n+b ≤ d (2*n) * (n+b) := Nat.le_mul_of_pos_left _ (hd _)
    unfold rows
    omega
  · intro t ht
    obtain ⟨hi, hc⟩ := hrow t ht
    have heq : rows n b + d (2*n) * a * t = rows n (a*t+b) := by
      unfold rows
      ring
    rw [heq]
    exact ⟨hx (2*n) _ (by omega), hc⟩

/-- Package a positive-step sequence as an exact-cardinality progression. -/
theorem image_AP (k x d : ℕ) (hd : 0 < d) :
    let u : ℕ → ℤ := fun i => ↑(x + d * i : ℕ)
    (u '' {i | i < k}).IsAPOfLengthWith k (x : ℤ) (d : ℤ) := by
  intro u
  have hu : Function.Injective u := by
    intro i j hij
    have h' : x + d * i = x + d * j := by unfold u at hij; exact_mod_cast hij
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h')
  constructor
  · rw [ENat.card_coe_set_eq, hu.encard_image, Set.Nat.encard_range]
  · ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq, Nat.cast_lt, u, Nat.cast_add,
      Nat.cast_mul, nsmul_eq_mul, mul_comm (d : ℤ), exists_prop]

end JSP992
