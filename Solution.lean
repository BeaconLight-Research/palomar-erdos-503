/-
Copyright 2026 Drew Garman / BeaconLight Research.
Licensed under the MIT License; see LICENSE.
-/
module

public import Erdos503Lower.Defs
import Erdos503Lower

@[expose] public section

namespace Erdos503

open scoped EuclideanGeometry

theorem erdos_503.variants.lower_bound (n : ℕ) :
    ∃ m ∈ {(A.ncard) | (A : Set (ℝ^n)) (_hA : A.IsIsosceles)}, (n + 1).choose 2 ≤ m :=
  Erdos503Lower.lower_bound_proved n

theorem erdos_503.variants.lower_bound_plus_one (n : ℕ) :
    ∃ m ∈ {(A.ncard) | (A : Set (ℝ^n)) (_hA : A.IsIsosceles)}, (n + 1).choose 2 + 1 ≤ m :=
  Erdos503Lower.lower_bound_plus_one_proved n

theorem erdos_503.variants.R6_lower :
    ∃ m ∈ {(A.ncard) | (A : Set (ℝ^6)) (_hA : A.IsIsosceles)}, 28 ≤ m :=
  Erdos503Lower.R6_lower_proved

theorem erdos_503.variants.R8_lower :
    ∃ m ∈ {(A.ncard) | (A : Set (ℝ^8)) (_hA : A.IsIsosceles)}, 45 ≤ m :=
  Erdos503Lower.R8_lower_proved

end Erdos503
