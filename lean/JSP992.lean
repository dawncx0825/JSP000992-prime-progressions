/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/- Statement adapted from FormalConjectures/ErdosProblems/1187.lean,
   commit 2512c4587496855544953c73874432e58fa3ab6d.
   The proof and supporting lemmas are new to this file. -/

import JSP992.Transfer
import JSP992.Obstruction
import Wikipedia.GreenTao

namespace JSP992

/-- Every finite shape has monochromatic affine copies in primes arbitrarily far out. -/
theorem prime_pattern {κ : Type} [Finite κ] (c : ℤ → κ) (S : Finset ℕ) (B : ℕ) :
    ∃ x d : ℕ, B < x ∧ 0 < d ∧ ∃ γ : κ, ∀ t ∈ S,
      (x + d * t).Prime ∧ c (↑(x + d * t : ℕ)) = γ := by
  exact transfer (A := {p : ℕ | Nat.Prime p}) GreenTao.green_tao c S B

end JSP992

namespace Erdos1187

/-- First question of Erdős 1187, with progression cardinality explicitly verified. -/
theorem erdos_1187.parts.i : ∀ k : ℕ, 3 ≤ k →
    ∀ (κ : Type) [Finite κ] (c : ℤ → κ), ∃ S : Set ℤ, S.IsAPOfLength k ∧
      (∀ n ∈ S, ∃ p : ℕ, p.Prime ∧ (p : ℤ) = n) ∧
        ∃ γ : κ, ∀ n ∈ S, c n = γ := by
  intro k _ κ _ c
  obtain ⟨x, d, _, hd, γ, h⟩ := JSP992.prime_pattern c (Finset.range k) 0
  let u : ℕ → ℤ := fun i => ↑(x + d * i : ℕ)
  refine ⟨u '' {i | i < k}, ⟨x, d, JSP992.image_AP k x d hd⟩, ?_, γ, ?_⟩
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨x + d * i, (h i (Finset.mem_range.mpr hi)).1, rfl⟩
  · rintro _ ⟨i, hi, rfl⟩
    exact (h i (Finset.mem_range.mpr hi)).2

end Erdos1187

namespace JSP992

/-- Indexing a progression in the domain of a coloring of the positive integers. -/
def term (x : ℕ+) (d i : ℕ) : ℕ+ := ⟨x.val + d * i, Nat.add_pos_left x.property _⟩

/-- The prime-terms conclusion directly on the positive integers. -/
theorem positive_primes (k : ℕ) {κ : Type} [Finite κ] (c : ℕ+ → κ) (B : ℕ) :
    ∃ (x : ℕ+) (d : ℕ), B < x.val ∧ 0 < d ∧ ∃ γ : κ, ∀ i < k,
      Nat.Prime (term x d i).val ∧ c (term x d i) = γ := by
  let extend (z : ℤ) := if h : 0 < z.toNat then c ⟨z.toNat, h⟩ else c 1
  obtain ⟨x, d, hx, hd, γ, h⟩ := prime_pattern extend (Finset.range k) B
  have hx' : 0 < x := by omega
  refine ⟨⟨x, hx'⟩, d, hx, hd, γ, ?_⟩
  intro i hi
  obtain ⟨hp, hc⟩ := h i (Finset.mem_range.mpr hi)
  refine ⟨hp, ?_⟩
  change c ⟨x + d * i, hp.pos⟩ = γ
  simpa only [extend, Int.toNat_natCast, dite_eq_left hp.pos] using hc

/-- The same two-color obstruction on the positive integers. -/
theorem positive_obstruction :
    ∃ c : ℕ+ → Bool, ∀ k : ℕ, 3 ≤ k → ∀ (x : ℕ+) (p : ℕ), p.Prime →
      ¬ ∃ γ, ∀ i < k, c (term x p i) = γ := by
  refine ⟨fun y => stripe y.val, ?_⟩
  intro k hk x p hp hm
  apply avoids_all k hk x.val p hp _ (image_AP k x.val p hp.pos)
  obtain ⟨γ, hγ⟩ := hm
  refine ⟨γ, ?_⟩
  rintro _ ⟨i, hi, rfl⟩
  exact hγ i hi

end JSP992
