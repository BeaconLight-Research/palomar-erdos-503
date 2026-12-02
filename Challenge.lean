/-
Copyright 2025 The Formal Conjectures Authors.
Modifications Copyright 2026 Drew Garman / BeaconLight Research.

The definitions `Set.Triplewise`, `IsIsosceles`, `Set.IsIsosceles`, and the statement
`Erdos503.erdos_503.variants.lower_bound` are reproduced from
`google-deepmind/formal-conjectures` (Apache-2.0). All other material in this repository
is licensed under the MIT License; see LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Erdős Problem 503: General and Tight Lower Bounds for Isosceles Sets in ℝⁿ

A subset $A \subseteq \mathbb{R}^n$ is *isosceles* if $A$ is nonempty and every three distinct
points of $A$ determine an isosceles triangle (at least two of their three pairwise distances are
equal).

This file states:
1. `Erdos503.erdos_503.variants.lower_bound`: verbatim from
   `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/503.lean`, commit
   `fd5737c67684dc91279cdb2d54f7627e5e924b3c`): for every $n \in \mathbb{N}$, there exists an
   isosceles set $A \subseteq \mathbb{R}^n$ with $|A| \ge \binom{n + 1}{2}$.
2. `Erdos503.erdos_503.variants.lower_bound_plus_one`: tightened general lower bound
   $|A| \ge \binom{n + 1}{2} + 1$ for every $n \in \mathbb{N}$ (regular simplex edge midpoints
   together with their centroid).
3. `Erdos503.erdos_503.variants.R6_lower`: $|A| \ge 28$ in $\mathbb{R}^6$ (the 27 vertices of the
   Schläfli polytope $2_{21}$ together with its circumcenter, matching Blokhuis's $\binom{8}{2} = 28$
   upper bound).
4. `Erdos503.erdos_503.variants.R8_lower`: $|A| \ge 45$ in $\mathbb{R}^8$ (Lisoněk's 45-point
   two-distance set in $\mathbb{Q}^9$, matching Blokhuis's $\binom{10}{2} = 45$ upper bound).

*References:*
- A. Blokhuis, *Few-distance sets*, CWI Tract **7**, Centrum voor Wiskunde en Informatica,
  Amsterdam, 1984, iv+70 pp.
- P. Lisoněk, *New maximal two-distance sets*, J. Combin. Theory Ser. A **77** (1997), no. 2,
  318–338, https://doi.org/10.1006/jcta.1997.2749.
- Erdős Problems, Problem 503, https://www.erdosproblems.com/503.
-/

namespace Set

/-- The ternary relation `r` holds triplewise on the set `s` if `r x y z` for all *distinct*
`x y z ∈ s`. -/
protected def Triplewise {α : Type*} (s : Set α) (r : α → α → α → Prop) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃z⦄, z ∈ s → x ≠ y → y ≠ z → x ≠ z → r x y z

end Set

def IsIsosceles {α : Type*} [Dist α] (p q r : α) : Prop :=
  dist p q = dist q r ∨ dist q r = dist r p ∨ dist r p = dist p q

nonrec def Set.IsIsosceles {α : Type} [Dist α] (A : Set α) :=
  Nonempty A ∧ A.Triplewise (IsIsosceles · · ·)

scoped[EuclideanGeometry] notation "ℝ^" n:arg => EuclideanSpace ℝ (Fin n)

namespace Erdos503

open scoped EuclideanGeometry

/--
Alweiss has observed a lower bound of $\binom{n + 1}{2}$ follows from considering the subset of
$\mathbb{R}^{n + 1}$ formed of all vectors $e_i + e_j$ where $e_i$, $e_j$ are distinct coordinate
vectors. This set can be viewed as a subset of some $\mathbb{R}^n$, and is easily checked to have
the required property.
-/
theorem erdos_503.variants.lower_bound (n : ℕ) :
    ∃ m ∈ {(A.ncard) | (A : Set (ℝ^n)) (_hA : A.IsIsosceles)}, (n + 1).choose 2 ≤ m := by
  sorry

/--
Tighter general lower bound: for every $n \in \mathbb{N}$, there exists an isosceles set
$A \subseteq \mathbb{R}^n$ of cardinality $\binom{n + 1}{2} + 1$, obtained by adjoining the
centroid to the edge midpoints of a regular $n$-simplex (and `{0}`, `{0, 1}` for $n = 0, 1$).
-/
theorem erdos_503.variants.lower_bound_plus_one (n : ℕ) :
    ∃ m ∈ {(A.ncard) | (A : Set (ℝ^n)) (_hA : A.IsIsosceles)}, (n + 1).choose 2 + 1 ≤ m := by
  sorry

/--
Tight lower bound in $\mathbb{R}^6$: there exists an isosceles set of size 28 (the 27 vertices of
the Schläfli polytope $2_{21}$ plus its circumcenter), matching Blokhuis's $\binom{8}{2} = 28$
upper bound.
-/
theorem erdos_503.variants.R6_lower :
    ∃ m ∈ {(A.ncard) | (A : Set (ℝ^6)) (_hA : A.IsIsosceles)}, 28 ≤ m := by
  sorry

/--
Tight lower bound in $\mathbb{R}^8$: there exists an isosceles set of size 45 (Lisoněk's 1997
purely rational 45-point two-distance set in the hyperplane $\sum x_k = 2$ of $\mathbb{R}^9$),
matching Blokhuis's $\binom{10}{2} = 45$ upper bound.
-/
theorem erdos_503.variants.R8_lower :
    ∃ m ∈ {(A.ncard) | (A : Set (ℝ^8)) (_hA : A.IsIsosceles)}, 45 ≤ m := by
  sorry

end Erdos503
