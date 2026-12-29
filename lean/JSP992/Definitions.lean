/-
Copyright 2025 The Formal Conjectures Authors.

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

import Wikipedia.SzemeredisTheorem.FormalConjectures139

/- Adapted from FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean,
   commit 2512c4587496855544953c73874432e58fa3ab6d. The dependency supplies
   the two set definitions. Check them here by definitional equality. -/

variable {α : Type*} [AddCommMonoid α]

example (s : Set α) (l : ℕ∞) (a d : α) :
    s.IsAPOfLengthWith l a d ↔
      ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)} := Iff.rfl

example (s : Set α) (l : ℕ∞) :
    s.IsAPOfLength l ↔ ∃ a d : α, s.IsAPOfLengthWith l a d := Iff.rfl
