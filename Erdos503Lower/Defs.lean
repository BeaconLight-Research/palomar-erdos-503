/-
Copyright 2025 The Formal Conjectures Authors.
Modifications Copyright 2026 Drew Garman / BeaconLight Research.

The definitions `Set.Triplewise`, `IsIsosceles`, and `Set.IsIsosceles` are reproduced from
`google-deepmind/formal-conjectures` (Apache-2.0).
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card

@[expose] public section

namespace Set

protected def Triplewise {α : Type*} (s : Set α) (r : α → α → α → Prop) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃z⦄, z ∈ s → x ≠ y → y ≠ z → x ≠ z → r x y z

end Set

def IsIsosceles {α : Type*} [Dist α] (p q r : α) : Prop :=
  dist p q = dist q r ∨ dist q r = dist r p ∨ dist r p = dist p q

nonrec def Set.IsIsosceles {α : Type} [Dist α] (A : Set α) :=
  Nonempty A ∧ A.Triplewise (IsIsosceles · · ·)

scoped[EuclideanGeometry] notation "ℝ^" n:arg => EuclideanSpace ℝ (Fin n)
