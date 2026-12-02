/-
Copyright 2026 Drew Garman / BeaconLight Research.
Licensed under the MIT License; see LICENSE.
-/
module

public import Erdos503Lower.Defs
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

namespace Erdos503Lower

open scoped EuclideanGeometry

/-! ## General Helper Lemmas -/

/-- Distance equality is equivalent to squared-distance equality in a metric space. -/
private lemma dist_eq_of_dist_sq_eq {α : Type*} [PseudoMetricSpace α] {x y u v : α}
    (h : dist x y ^ 2 = dist u v ^ 2) : dist x y = dist u v := by
  have h1 : 0 ≤ dist x y := dist_nonneg
  have h2 : 0 ≤ dist u v := dist_nonneg
  nlinarith

/-- If every pair of distinct points in `A` has squared distance in `{d₁, d₂}`, then `A` is
triplewise isosceles. -/
private lemma triplewise_isIsosceles_of_two_dist_sq {α : Type*} [PseudoMetricSpace α]
    {A : Set α} {d₁ d₂ : ℝ}
    (h : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → dist x y ^ 2 = d₁ ∨ dist x y ^ 2 = d₂) :
    A.Triplewise (IsIsosceles · · ·) := by
  intro x hx y hy z hz hxy hyz hxz
  have h1 := h x hx y hy hxy
  have h2 := h y hy z hz hyz
  have h3 := h z hz x hx hxz.symm
  unfold IsIsosceles
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  · exact Or.inl (dist_eq_of_dist_sq_eq (h1.trans h2.symm))
  · exact Or.inl (dist_eq_of_dist_sq_eq (h1.trans h2.symm))
  · exact Or.inr (Or.inr (dist_eq_of_dist_sq_eq (h3.trans h1.symm)))
  · exact Or.inr (Or.inl (dist_eq_of_dist_sq_eq (h2.trans h3.symm)))
  · exact Or.inr (Or.inl (dist_eq_of_dist_sq_eq (h2.trans h3.symm)))
  · exact Or.inr (Or.inr (dist_eq_of_dist_sq_eq (h3.trans h1.symm)))
  · exact Or.inl (dist_eq_of_dist_sq_eq (h1.trans h2.symm))
  · exact Or.inl (dist_eq_of_dist_sq_eq (h1.trans h2.symm))

/-- Adding a point `c` equidistant from all points of a triplewise-isosceles set `A` preserves the
triplewise-isosceles property. -/
private lemma triplewise_isIsosceles_insert_center {α : Type*} [PseudoMetricSpace α]
    {A : Set α} {c : α} {r : ℝ}
    (hA : A.Triplewise (IsIsosceles · · ·))
    (hc : ∀ x ∈ A, dist x c ^ 2 = r) :
    (insert c A).Triplewise (IsIsosceles · · ·) := by
  intro x hx y hy z hz hxy hyz hxz
  rcases hx with rfl | hx <;> rcases hy with rfl | hy <;> rcases hz with rfl | hz
  · exact (hxy rfl).elim
  · exact (hxy rfl).elim
  · exact (hxz rfl).elim
  · unfold IsIsosceles
    right; right
    have h1 : dist z x ^ 2 = r := hc z hz
    have h2 : dist x y ^ 2 = r := by rw [dist_comm]; exact hc y hy
    exact dist_eq_of_dist_sq_eq (h1.trans h2.symm)
  · exact (hyz rfl).elim
  · unfold IsIsosceles
    left
    have h1 : dist x y ^ 2 = r := hc x hx
    have h2 : dist y z ^ 2 = r := by rw [dist_comm]; exact hc z hz
    exact dist_eq_of_dist_sq_eq (h1.trans h2.symm)
  · unfold IsIsosceles
    right; left
    have h1 : dist y z ^ 2 = r := hc y hy
    have h2 : dist z x ^ 2 = r := by rw [dist_comm]; exact hc x hx
    exact dist_eq_of_dist_sq_eq (h1.trans h2.symm)
  · exact hA hx hy hz hxy hyz hxz

/-- Squared Euclidean distance on `ℝ^m` expressed as a finite sum of squared coordinate differences. -/
private lemma euclidean_dist_sq {m : ℕ} (x y : ℝ^m) :
    dist x y ^ 2 = ∑ k : Fin m, (x k - y k) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _)]
  congr 1
  ext k
  rw [Real.dist_eq, sq_abs]

/-- Any affine hyperplane `{x ∈ ℝ^(n+1) | ⟪w, x⟫ = c}` orthogonal to a nonzero vector `w` embeds
isometrically into `ℝ^n`. -/
private lemma exists_isometric_embedding_of_orthogonal_hyperplane
    (n : ℕ) (w : ℝ^(n + 1)) (hw : w ≠ 0) :
    ∃ f : ℝ^(n + 1) → ℝ^n,
      ∀ x y : ℝ^(n + 1), inner ℝ w x = inner ℝ w y → dist (f x) (f y) = dist x y := by
  let L : Submodule ℝ (ℝ^(n + 1)) := Submodule.span ℝ {w}
  let H : Submodule ℝ (ℝ^(n + 1)) := Lᗮ
  have hL : Module.finrank ℝ L = 1 := finrank_span_singleton hw
  have hadd : Module.finrank ℝ L + Module.finrank ℝ H = n + 1 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal L
    rw [finrank_euclideanSpace_fin] at h1
    exact h1
  have hH : Module.finrank ℝ H = n := by omega
  let b : OrthonormalBasis (Fin n) ℝ H := (stdOrthonormalBasis ℝ H).reindex (finCongr hH)
  let Φ : H ≃ₗᵢ[ℝ] ℝ^n := b.repr
  let P : ℝ^(n + 1) →L[ℝ] H := H.orthogonalProjectionOnto
  refine ⟨fun x => Φ (P x), fun x y hxy => ?_⟩
  have hmem : x - y ∈ H := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [Submodule.mem_span_singleton] at hu
    rcases hu with ⟨c, rfl⟩
    rw [inner_smul_left, inner_sub_right]
    simp [hxy]
  rw [dist_eq_norm, dist_eq_norm, ← map_sub Φ, Φ.norm_map, ← map_sub P,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x - y, hmem⟩]
  rfl

/-- Transport an isosceles finite set lying in an orthogonal hyperplane of `ℝ^(n+1)` to `ℝ^n`. -/
private lemma exists_isosceles_of_hyperplane_finset
    {n : ℕ} {w : ℝ^(n + 1)} (hw : w ≠ 0) {c : ℝ}
    (S : Finset (ℝ^(n + 1))) (hS_ne : S.Nonempty)
    (hS_hyp : ∀ x ∈ S, inner ℝ w x = c)
    (hS_iso : (S : Set (ℝ^(n + 1))).Triplewise (IsIsosceles · · ·)) :
    ∃ A : Set (ℝ^n), A.IsIsosceles ∧ A.ncard = S.card := by
  obtain ⟨f, hf⟩ := exists_isometric_embedding_of_orthogonal_hyperplane n w hw
  refine ⟨f '' (S : Set (ℝ^(n + 1))), ?_, ?_⟩
  · constructor
    · obtain ⟨x, hx⟩ := hS_ne
      exact ⟨⟨f x, ⟨x, hx, rfl⟩⟩⟩
    · intro a ha b hb d hd hab hbd had
      rcases ha with ⟨x, hx, rfl⟩
      rcases hb with ⟨y, hy, rfl⟩
      rcases hd with ⟨z, hz, rfl⟩
      have hxy : x ≠ y := fun h => hab (congrArg f h)
      have hyz : y ≠ z := fun h => hbd (congrArg f h)
      have hxz : x ≠ z := fun h => had (congrArg f h)
      have hiso := hS_iso hx hy hz hxy hyz hxz
      unfold IsIsosceles at hiso ⊢
      rw [hf x y ((hS_hyp x hx).trans (hS_hyp y hy).symm),
          hf y z ((hS_hyp y hy).trans (hS_hyp z hz).symm),
          hf z x ((hS_hyp z hz).trans (hS_hyp x hx).symm)]
      exact hiso
  · have hinj : Set.InjOn f (S : Set (ℝ^(n + 1))) := by
      intro x hx y hy hxy
      have hd : dist x y = 0 := by
        rw [← hf x y ((hS_hyp x hx).trans (hS_hyp y hy).symm), hxy, dist_self]
      exact dist_eq_zero.mp hd
    rw [hinj.ncard_image, Set.ncard_coe_finset]

/-! ## Part 1: General Dimension Lower Bounds — `C(n+1, 2)` and `C(n+1, 2) + 1` -/

/-- Indicator vector of a 2-element subset `s ⊆ Fin m` in `ℝ^m`. -/
private noncomputable def pairVec {m : ℕ} (s : Finset (Fin m)) : ℝ^m :=
  WithLp.equiv 2 (Fin m → ℝ) |>.symm (fun k => if k ∈ s then 1 else 0)

private lemma pairVec_apply {m : ℕ} (s : Finset (Fin m)) (k : Fin m) :
    pairVec s k = if k ∈ s then 1 else 0 := rfl

private lemma pairVec_injective {m : ℕ} : Function.Injective (@pairVec m) := by
  intro s t h
  ext k
  have hk := congrFun (congrArg (WithLp.equiv 2 (Fin m → ℝ)) h) k
  simp only [pairVec, Equiv.apply_symm_apply] at hk
  by_cases hs : k ∈ s <;> by_cases ht : k ∈ t <;> simp_all

private lemma pairVec_sum {m : ℕ} {s : Finset (Fin m)} (hs : s.card = 2) :
    ∑ k : Fin m, pairVec s k = 2 := by
  simp only [pairVec_apply, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hs]
  norm_num

private lemma pairVec_dist_sq {m : ℕ} {s t : Finset (Fin m)} (hs : s.card = 2) (ht : t.card = 2)
    (hne : s ≠ t) :
    dist (pairVec s) (pairVec t) ^ 2 = 2 ∨ dist (pairVec s) (pairVec t) ^ 2 = 4 := by
  rw [euclidean_dist_sq]
  have hterm : ∀ k : Fin m,
      (pairVec s k - pairVec t k) ^ 2 =
        (if k ∈ s then (1 : ℝ) else 0) + (if k ∈ t then 1 else 0) -
          2 * (if k ∈ s ∩ t then 1 else 0) := by
    intro k
    by_cases h1 : k ∈ s <;> by_cases h2 : k ∈ t
    · simp [pairVec_apply, h1, h2]; norm_num
    · simp [pairVec_apply, h1, h2]
    · simp [pairVec_apply, h1, h2]
    · simp [pairVec_apply, h1, h2]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hs, ht]
  have hlt : (s ∩ t).card < 2 := by
    by_contra hge
    push Not at hge
    have heq1 : s ∩ t = s := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have heq2 : s ∩ t = t := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hne (heq1.symm.trans heq2)
  have h01 : (s ∩ t).card = 0 ∨ (s ∩ t).card = 1 := by omega
  rcases h01 with h0 | h1
  · right; rw [h0]; norm_num
  · left; rw [h1]; norm_num

/-- All-ones vector in `ℝ^m`. -/
private noncomputable def onesVec (m : ℕ) : ℝ^m :=
  WithLp.equiv 2 (Fin m → ℝ) |>.symm (fun _ => 1)

private lemma onesVec_ne_zero (n : ℕ) : onesVec (n + 1) ≠ 0 := by
  intro h
  have h0 := congrFun (congrArg (WithLp.equiv 2 (Fin (n + 1) → ℝ)) h) 0
  simp [onesVec] at h0

private lemma inner_onesVec {m : ℕ} (x : ℝ^m) : inner ℝ (onesVec m) x = ∑ k : Fin m, x k := by
  rw [PiLp.inner_apply]
  congr 1; ext k
  simp [onesVec]

/-- Centroid `(2/(n+1), ..., 2/(n+1)) ∈ ℝ^(n+1)` of the simplex edge midpoints. -/
private noncomputable def centroidVec (n : ℕ) : ℝ^(n + 1) :=
  WithLp.equiv 2 (Fin (n + 1) → ℝ) |>.symm (fun _ => 2 / (n + 1 : ℝ))

private lemma centroidVec_sum (n : ℕ) : ∑ k : Fin (n + 1), centroidVec n k = 2 := by
  have hne : (n + 1 : ℝ) ≠ 0 := by positivity
  simp only [centroidVec, WithLp.equiv_symm_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  field_simp

private lemma dist_sq_pairVec_centroid (n : ℕ) {s : Finset (Fin (n + 1))} (hs : s.card = 2) :
    dist (pairVec s) (centroidVec n) ^ 2 = 2 - 4 / (n + 1 : ℝ) := by
  rw [euclidean_dist_sq]
  have hne : (n + 1 : ℝ) ≠ 0 := by positivity
  have hterm : ∀ k : Fin (n + 1),
      (pairVec s k - centroidVec n k) ^ 2 =
        (if k ∈ s then (1 : ℝ) else 0) * (1 - 4 / (n + 1 : ℝ)) + (2 / (n + 1 : ℝ)) ^ 2 := by
    intro k
    by_cases hk : k ∈ s
    · simp [pairVec_apply, centroidVec, hk]; ring
    · simp [pairVec_apply, centroidVec, hk]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_boole,
    Finset.filter_mem_eq_inter, Finset.univ_inter, hs, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

/-- For every `n : ℕ`, there exists an isosceles set in `ℝ^n` of cardinality `C(n+1, 2) + 1`
(simplex edge midpoints + centroid for `n ≥ 2`, `{0}` for `n = 0`, `{0, 1}` for `n = 1`). -/
private theorem simplex_midpoints_plus_centroid_isosceles (n : ℕ) :
    ∃ A : Set (ℝ^n), A.IsIsosceles ∧ A.ncard = (n + 1).choose 2 + 1 := by
  match n with
  | 0 =>
    refine ⟨{0}, ⟨⟨⟨0, rfl⟩⟩, ?_⟩, by simp⟩
    intro x hx y hy z hz hxy _ _
    simp only [Set.mem_singleton_iff] at hx hy
    exact (hxy (hx.trans hy.symm)).elim
  | 1 =>
    let p₀ : ℝ^1 := 0
    let p₁ : ℝ^1 := onesVec 1
    have hne : p₀ ≠ p₁ := (onesVec_ne_zero 0).symm
    refine ⟨{p₀, p₁}, ⟨⟨⟨p₀, Or.inl rfl⟩⟩, ?_⟩, ?_⟩
    · intro x hx y hy z hz hxy hyz hxz
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
        first | exact (hxy rfl).elim | exact (hyz rfl).elim | exact (hxz rfl).elim
    · rw [Set.ncard_pair hne]; rfl
  | n + 2 =>
    let m := n + 2
    let P : Finset (Finset (Fin (m + 1))) := (Finset.univ : Finset (Fin (m + 1))).powersetCard 2
    let S : Finset (ℝ^(m + 1)) := P.image pairVec
    let c : ℝ^(m + 1) := centroidVec m
    have hc_not_mem : c ∉ S := by
      intro hc
      rcases Finset.mem_image.mp hc with ⟨s, _, hs⟩
      have h0 := congrFun (congrArg (WithLp.equiv 2 (Fin (m + 1) → ℝ)) hs) 0
      simp only [pairVec, c, centroidVec, Equiv.apply_symm_apply] at h0
      have hm : (3 : ℝ) ≤ (m + 1 : ℝ) := by
        have : (3 : ℕ) ≤ m + 1 := by omega
        exact_mod_cast this
      split_ifs at h0
      · have : (2 : ℝ) = (m + 1 : ℝ) := by
          have hpos : (0 : ℝ) < (m + 1 : ℝ) := by linarith
          field_simp at h0; linarith
        linarith
      · have hpos : (0 : ℝ) < (m + 1 : ℝ) := by linarith
        have : (0 : ℝ) < 2 / (m + 1 : ℝ) := div_pos (by norm_num) hpos
        linarith
    let S' : Finset (ℝ^(m + 1)) := insert c S
    have hS'_card : S'.card = (m + 1).choose 2 + 1 := by
      rw [Finset.card_insert_of_notMem hc_not_mem, Finset.card_image_of_injective _ pairVec_injective,
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hS'_ne : S'.Nonempty := Finset.insert_nonempty c S
    have hS'_hyp : ∀ x ∈ S', inner ℝ (onesVec (m + 1)) x = 2 := by
      intro x hx
      rw [inner_onesVec]
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact centroidVec_sum m
      · rcases Finset.mem_image.mp hxS with ⟨s, hs, rfl⟩
        exact pairVec_sum (Finset.mem_powersetCard.mp hs).2
    have hS_iso : (S : Set (ℝ^(m + 1))).Triplewise (IsIsosceles · · ·) := by
      apply triplewise_isIsosceles_of_two_dist_sq (d₁ := 2) (d₂ := 4)
      intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
      exact pairVec_dist_sq (Finset.mem_powersetCard.mp hs).2
        (Finset.mem_powersetCard.mp ht).2 (fun h => hxy (congrArg pairVec h))
    have hS'_iso : (S' : Set (ℝ^(m + 1))).Triplewise (IsIsosceles · · ·) := by
      have hcoe : (S' : Set (ℝ^(m + 1))) = insert c (S : Set (ℝ^(m + 1))) := Finset.coe_insert c S
      rw [hcoe]
      apply triplewise_isIsosceles_insert_center hS_iso (r := 2 - 4 / (m + 1 : ℝ))
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
      exact dist_sq_pairVec_centroid m (Finset.mem_powersetCard.mp hs).2
    obtain ⟨A, hA_iso, hA_card⟩ :=
      exists_isosceles_of_hyperplane_finset (onesVec_ne_zero m) S' hS'_ne hS'_hyp hS'_iso
    exact ⟨A, hA_iso, hA_card.trans hS'_card⟩

public theorem lower_bound_plus_one_proved (n : ℕ) :
    ∃ m ∈ {(A.ncard) | (A : Set (ℝ^n)) (_hA : A.IsIsosceles)}, (n + 1).choose 2 + 1 ≤ m := by
  obtain ⟨A, hA, hcard⟩ := simplex_midpoints_plus_centroid_isosceles n
  exact ⟨A.ncard, ⟨A, hA, rfl⟩, by omega⟩

public theorem lower_bound_proved (n : ℕ) :
    ∃ m ∈ {(A.ncard) | (A : Set (ℝ^n)) (_hA : A.IsIsosceles)}, (n + 1).choose 2 ≤ m := by
  obtain ⟨m, hm, hle⟩ := lower_bound_plus_one_proved n
  exact ⟨m, hm, Nat.le_trans (Nat.le_succ _) hle⟩

/-! ## Part 2: Exact `R8` (`iso(8) ≥ 45`) — Lisoněk's Purely Rational 45-Point Construction in `ℚ^9` -/

/-- Lisoněk's Type B vector `-e_m + (1/3) 1_9 ∈ ℝ^9` (all coordinates in `{-2/3, 1/3}`). -/
private noncomputable def lisonekB (m : Fin 9) : ℝ^9 :=
  WithLp.equiv 2 (Fin 9 → ℝ) |>.symm (fun k => if k = m then -2 / 3 else 1 / 3)

private lemma lisonekB_apply (m k : Fin 9) :
    lisonekB m k = if k = m then -2 / 3 else 1 / 3 := rfl

private lemma lisonekB_injective : Function.Injective lisonekB := by
  intro m₁ m₂ h
  have hm := congrFun (congrArg (WithLp.equiv 2 (Fin 9 → ℝ)) h) m₁
  simp only [lisonekB, Equiv.apply_symm_apply, ↓reduceIte] at hm
  by_contra hne
  have : m₁ ≠ m₂ := hne
  simp only [this, ↓reduceIte] at hm
  norm_num at hm

private lemma lisonekB_sum (m : Fin 9) : ∑ k : Fin 9, lisonekB m k = 2 := by
  have hterm : ∀ k : Fin 9, lisonekB m k = (1 / 3 : ℝ) - (if k = m then 1 else 0) := by
    intro k
    by_cases hk : k = m
    · simp [lisonekB_apply, hk]; norm_num
    · simp [lisonekB_apply, hk]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  norm_num

private lemma lisonekB_dist_sq (m₁ m₂ : Fin 9) (hne : m₁ ≠ m₂) :
    dist (lisonekB m₁) (lisonekB m₂) ^ 2 = 2 := by
  rw [euclidean_dist_sq]
  have hterm : ∀ k : Fin 9,
      (lisonekB m₁ k - lisonekB m₂ k) ^ 2 =
        (if k = m₁ then (1 : ℝ) else 0) + (if k = m₂ then 1 else 0) := by
    intro k
    by_cases h1 : k = m₁ <;> by_cases h2 : k = m₂
    · exact (hne (h1.symm.trans h2)).elim
    · subst h1; simp [lisonekB_apply, hne]; norm_num
    · subst h2; simp [lisonekB_apply, hne.symm]; norm_num
    · simp [lisonekB_apply, h1, h2]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  norm_num

private lemma lisonekAB_dist_sq {s : Finset (Fin 9)} (hs : s.card = 2) (m : Fin 9) :
    dist (pairVec s) (lisonekB m) ^ 2 = 2 ∨ dist (pairVec s) (lisonekB m) ^ 2 = 4 := by
  rw [euclidean_dist_sq]
  have hterm : ∀ k : Fin 9,
      (pairVec s k - lisonekB m k) ^ 2 =
        (1 / 9 : ℝ) + (1 / 3 : ℝ) * (if k ∈ s then 1 else 0) +
          (1 / 3 : ℝ) * (if k = m then 1 else 0) +
          2 * (if k ∈ s ∧ k = m then 1 else 0) := by
    intro k
    by_cases h2 : k = m
    · subst h2
      by_cases h1 : k ∈ s <;> (simp [pairVec_apply, lisonekB_apply, h1]; norm_num)
    · by_cases h1 : k ∈ s <;> (simp [pairVec_apply, lisonekB_apply, h1, h2]; norm_num)
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Finset.sum_ite_eq', Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.univ_inter, hs]
  simp only [Finset.mem_univ, ↓reduceIte]
  have hcm : (Finset.univ.filter fun k : Fin 9 => k ∈ s ∧ k = m).card =
      if m ∈ s then 1 else 0 := by
    by_cases hm : m ∈ s
    · have : (Finset.univ.filter fun k : Fin 9 => k ∈ s ∧ k = m) = {m} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hm, h⟩⟩
      rw [this, Finset.card_singleton, ite_eq_left hm]
    · have : (Finset.univ.filter fun k : Fin 9 => k ∈ s ∧ k = m) = ∅ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]; intro hks hkm; exact hm (hkm ▸ hks)
      rw [this, Finset.card_empty, ite_eq_right hm]
  rw [hcm]
  by_cases hm : m ∈ s
  · right; rw [ite_eq_left hm]; norm_num
  · left; rw [ite_eq_right hm]; norm_num

/-- Lisoněk's 45-point purely rational 2-distance set in the hyperplane `∑ x_k = 2` of `ℝ^9`. -/
private noncomputable def lisonek45 : Finset (ℝ^9) :=
  ((Finset.univ : Finset (Fin 9)).powersetCard 2).image pairVec ∪
  (Finset.univ : Finset (Fin 9)).image lisonekB

private lemma lisonek45_disjoint :
    Disjoint
      (((Finset.univ : Finset (Fin 9)).powersetCard 2).image pairVec)
      ((Finset.univ : Finset (Fin 9)).image lisonekB) := by
  rw [Finset.disjoint_left]
  intro x hxA hxB
  rcases Finset.mem_image.mp hxA with ⟨s, _, rfl⟩
  rcases Finset.mem_image.mp hxB with ⟨m, _, hm⟩
  have h0 := congrFun (congrArg (WithLp.equiv 2 (Fin 9 → ℝ)) hm) 0
  simp only [pairVec, lisonekB, Equiv.apply_symm_apply] at h0
  split_ifs at h0 <;> norm_num at h0

private theorem lisonek45_card : lisonek45.card = 45 := by
  rw [lisonek45, Finset.card_union_of_disjoint lisonek45_disjoint,
    Finset.card_image_of_injective _ pairVec_injective,
    Finset.card_image_of_injective _ lisonekB_injective,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  decide

private theorem lisonek45_two_dist_sq :
    ∀ x ∈ lisonek45, ∀ y ∈ lisonek45, x ≠ y → dist x y ^ 2 = 2 ∨ dist x y ^ 2 = 4 := by
  intro x hx y hy hxy
  rw [lisonek45, Finset.mem_union] at hx hy
  rcases hx with hxA | hxB <;> rcases hy with hyA | hyB
  · rcases Finset.mem_image.mp hxA with ⟨s, hs, rfl⟩
    rcases Finset.mem_image.mp hyA with ⟨t, ht, rfl⟩
    exact pairVec_dist_sq (Finset.mem_powersetCard.mp hs).2
      (Finset.mem_powersetCard.mp ht).2 (fun h => hxy (congrArg pairVec h))
  · rcases Finset.mem_image.mp hxA with ⟨s, hs, rfl⟩
    rcases Finset.mem_image.mp hyB with ⟨m, _, rfl⟩
    exact lisonekAB_dist_sq (Finset.mem_powersetCard.mp hs).2 m
  · rcases Finset.mem_image.mp hxB with ⟨m, _, rfl⟩
    rcases Finset.mem_image.mp hyA with ⟨s, hs, rfl⟩
    rw [dist_comm]
    exact lisonekAB_dist_sq (Finset.mem_powersetCard.mp hs).2 m
  · rcases Finset.mem_image.mp hxB with ⟨m₁, _, rfl⟩
    rcases Finset.mem_image.mp hyB with ⟨m₂, _, rfl⟩
    exact Or.inl (lisonekB_dist_sq m₁ m₂ (fun h => hxy (congrArg lisonekB h)))

private theorem exists_isosceles_R8_45 :
    ∃ A : Set (ℝ^8), A.IsIsosceles ∧ A.ncard = 45 := by
  have hne : lisonek45.Nonempty := by rw [← Finset.card_pos, lisonek45_card]; omega
  have hhyp : ∀ x ∈ lisonek45, inner ℝ (onesVec 9) x = 2 := by
    intro x hx
    rw [inner_onesVec]
    rw [lisonek45, Finset.mem_union] at hx
    rcases hx with hxA | hxB
    · rcases Finset.mem_image.mp hxA with ⟨s, hs, rfl⟩
      exact pairVec_sum (Finset.mem_powersetCard.mp hs).2
    · rcases Finset.mem_image.mp hxB with ⟨m, _, rfl⟩
      exact lisonekB_sum m
  have hiso : (lisonek45 : Set (ℝ^9)).Triplewise (IsIsosceles · · ·) :=
    triplewise_isIsosceles_of_two_dist_sq lisonek45_two_dist_sq
  obtain ⟨A, hA_iso, hA_card⟩ :=
    exists_isosceles_of_hyperplane_finset (onesVec_ne_zero 8) lisonek45 hne hhyp hiso
  exact ⟨A, hA_iso, hA_card.trans lisonek45_card⟩

public theorem R8_lower_proved :
    ∃ m ∈ {(A.ncard) | (A : Set (ℝ^8)) (_hA : A.IsIsosceles)}, 45 ≤ m := by
  obtain ⟨A, hA, hcard⟩ := exists_isosceles_R8_45
  exact ⟨A.ncard, ⟨A, hA, rfl⟩, by omega⟩

/-! ## Part 3: Exact `R6` (`iso(6) ≥ 28`) — Schläfli `2_{21}` (27 Spherical Points) + Center -/

/-- Normal vector `(1, 1, 1, 1, 1, 1, 0) ∈ ℝ^7` defining the 6D hyperplane `∑_{k < 6} x_k = 2`. -/
private noncomputable def schlafliNormal : ℝ^7 :=
  WithLp.equiv 2 (Fin 7 → ℝ) |>.symm (fun k => if k.val < 6 then 1 else 0)

private lemma schlafliNormal_ne_zero : schlafliNormal ≠ 0 := by
  intro h
  have h0 := congrFun (congrArg (WithLp.equiv 2 (Fin 7 → ℝ)) h) 0
  simp [schlafliNormal] at h0

private lemma inner_schlafliNormal (x : ℝ^7) :
    inner ℝ schlafliNormal x = ∑ k : Fin 6, x k.castSucc := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp only [schlafliNormal, WithLp.equiv_symm_apply, Fin.val_castSucc, Fin.is_lt, ↓reduceIte,
    Fin.val_last, lt_self_iff_false, RCLike.inner_apply, conj_trivial, mul_one, mul_zero, add_zero]

/-- Type U vertices of Schläfli `2_{21}` (15 points): `e_i + e_j` (`0 ≤ i < j < 6`) with `x_6 = 0`. -/
private noncomputable def schlafliU (s : Finset (Fin 6)) : ℝ^7 :=
  WithLp.equiv 2 (Fin 7 → ℝ) |>.symm (fun k =>
    if h : k.val < 6 then (if (⟨k.val, h⟩ : Fin 6) ∈ s then 1 else 0) else 0)

/-- Type V vertices of Schläfli `2_{21}` (12 points = 6 + 6):
`-1/2` at `m`, `+1/2` at `{0..5} \ {m}`, and `±√2/2` at index `6`. -/
private noncomputable def schlafliV (σ : Bool) (m : Fin 6) : ℝ^7 :=
  WithLp.equiv 2 (Fin 7 → ℝ) |>.symm (fun k =>
    if h : k.val < 6 then (if (⟨k.val, h⟩ : Fin 6) = m then -1 / 2 else 1 / 2)
    else (if σ then Real.sqrt 2 / 2 else -(Real.sqrt 2 / 2)))

/-- Circumcenter `(1/3, 1/3, 1/3, 1/3, 1/3, 1/3, 0) ∈ ℝ^7` of the 27 Schläfli vertices. -/
private noncomputable def schlafliCenter : ℝ^7 :=
  WithLp.equiv 2 (Fin 7 → ℝ) |>.symm (fun k => if k.val < 6 then 1 / 3 else 0)

private lemma schlafliU_castSucc (s : Finset (Fin 6)) (k : Fin 6) :
    schlafliU s k.castSucc = if k ∈ s then 1 else 0 := by
  simp [schlafliU]

private lemma schlafliU_last (s : Finset (Fin 6)) : schlafliU s (Fin.last 6) = 0 := by
  simp [schlafliU]

private lemma schlafliV_castSucc (σ : Bool) (m k : Fin 6) :
    schlafliV σ m k.castSucc = if k = m then -1 / 2 else 1 / 2 := by
  simp [schlafliV]

private lemma schlafliV_last (σ : Bool) (m : Fin 6) :
    schlafliV σ m (Fin.last 6) = if σ then Real.sqrt 2 / 2 else -(Real.sqrt 2 / 2) := by
  simp [schlafliV]

private lemma schlafliCenter_castSucc (k : Fin 6) : schlafliCenter k.castSucc = 1 / 3 := by
  simp [schlafliCenter]

private lemma schlafliCenter_last : schlafliCenter (Fin.last 6) = 0 := by
  simp [schlafliCenter]

private lemma schlafliU_injective : Function.Injective schlafliU := by
  intro s t h
  ext k
  have hk := congrFun (congrArg (WithLp.equiv 2 (Fin 7 → ℝ)) h) k.castSucc
  change schlafliU s k.castSucc = schlafliU t k.castSucc at hk
  rw [schlafliU_castSucc, schlafliU_castSucc] at hk
  by_cases hs : k ∈ s <;> by_cases ht : k ∈ t <;> simp_all

private lemma schlafliV_injective :
    Function.Injective (fun p : Bool × Fin 6 => schlafliV p.1 p.2) := by
  rintro ⟨σ₁, m₁⟩ ⟨σ₂, m₂⟩ h
  have hlast : schlafliV σ₁ m₁ (Fin.last 6) = schlafliV σ₂ m₂ (Fin.last 6) :=
    congrFun (congrArg (WithLp.equiv 2 (Fin 7 → ℝ)) h) (Fin.last 6)
  rw [schlafliV_last, schlafliV_last] at hlast
  have hσ : σ₁ = σ₂ := by
    cases σ₁ <;> cases σ₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at hlast ⊢
    · have hpos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
      linarith
    · have hpos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
      linarith
  subst hσ
  have hm : schlafliV σ₁ m₁ m₁.castSucc = schlafliV σ₁ m₂ m₁.castSucc :=
    congrFun (congrArg (WithLp.equiv 2 (Fin 7 → ℝ)) h) m₁.castSucc
  rw [schlafliV_castSucc, schlafliV_castSucc, ite_eq_left rfl] at hm
  by_contra hne
  have hmne : m₁ ≠ m₂ := fun heq => hne (by rw [heq])
  rw [ite_eq_right hmne] at hm
  norm_num at hm

private lemma schlafliU_hyp {s : Finset (Fin 6)} (hs : s.card = 2) :
    inner ℝ schlafliNormal (schlafliU s) = 2 := by
  rw [inner_schlafliNormal]
  simp only [schlafliU_castSucc, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hs]
  norm_num

private lemma schlafliV_hyp (σ : Bool) (m : Fin 6) :
    inner ℝ schlafliNormal (schlafliV σ m) = 2 := by
  rw [inner_schlafliNormal]
  have hterm : ∀ k : Fin 6, schlafliV σ m k.castSucc = (1 / 2 : ℝ) - (if k = m then 1 else 0) := by
    intro k; rw [schlafliV_castSucc]; split_ifs <;> norm_num
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  norm_num

private lemma schlafliCenter_hyp : inner ℝ schlafliNormal schlafliCenter = 2 := by
  rw [inner_schlafliNormal]
  simp only [schlafliCenter_castSucc, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

private lemma schlafliUU_dist_sq {s t : Finset (Fin 6)} (hs : s.card = 2) (ht : t.card = 2)
    (hne : s ≠ t) :
    dist (schlafliU s) (schlafliU t) ^ 2 = 2 ∨ dist (schlafliU s) (schlafliU t) ^ 2 = 4 := by
  rw [euclidean_dist_sq, Fin.sum_univ_castSucc, schlafliU_last, schlafliU_last]
  have h0 : ((0 : ℝ) - 0) ^ 2 = 0 := by norm_num
  rw [h0, add_zero]
  have hterm : ∀ k : Fin 6,
      (schlafliU s k.castSucc - schlafliU t k.castSucc) ^ 2 =
        (if k ∈ s then (1 : ℝ) else 0) + (if k ∈ t then 1 else 0) -
          2 * (if k ∈ s ∩ t then 1 else 0) := by
    intro k; rw [schlafliU_castSucc, schlafliU_castSucc]
    by_cases h1 : k ∈ s <;> by_cases h2 : k ∈ t
    · simp [h1, h2]; norm_num
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hs, ht]
  have hlt : (s ∩ t).card < 2 := by
    by_contra hge
    push Not at hge
    have heq1 : s ∩ t = s := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have heq2 : s ∩ t = t := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hne (heq1.symm.trans heq2)
  have h01 : (s ∩ t).card = 0 ∨ (s ∩ t).card = 1 := by omega
  rcases h01 with h | h
  · right; rw [h]; norm_num
  · left; rw [h]; norm_num

private lemma schlafliVV_dist_sq (σ₁ σ₂ : Bool) (m₁ m₂ : Fin 6) (hne : (σ₁, m₁) ≠ (σ₂, m₂)) :
    dist (schlafliV σ₁ m₁) (schlafliV σ₂ m₂) ^ 2 = 2 ∨
    dist (schlafliV σ₁ m₁) (schlafliV σ₂ m₂) ^ 2 = 4 := by
  rw [euclidean_dist_sq, Fin.sum_univ_castSucc, schlafliV_last, schlafliV_last]
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlast : ((if σ₁ then Real.sqrt 2 / 2 else -(Real.sqrt 2 / 2)) -
      (if σ₂ then Real.sqrt 2 / 2 else -(Real.sqrt 2 / 2))) ^ 2 =
      if σ₁ = σ₂ then 0 else 2 := by
    cases σ₁ <;> cases σ₂
    · simp
    · simp; nlinarith [hsq2]
    · simp
    · simp
  rw [hlast]
  by_cases hm : m₁ = m₂
  · subst hm
    have hσ : σ₁ ≠ σ₂ := fun h => hne (by rw [h])
    left
    simp [schlafliV_castSucc, hσ]
  · have hterm : ∀ k : Fin 6,
        (schlafliV σ₁ m₁ k.castSucc - schlafliV σ₂ m₂ k.castSucc) ^ 2 =
          (if k = m₁ then (1 : ℝ) else 0) + (if k = m₂ then 1 else 0) := by
      intro k; rw [schlafliV_castSucc, schlafliV_castSucc]
      by_cases h1 : k = m₁ <;> by_cases h2 : k = m₂
      · exact (hm (h1.symm.trans h2)).elim
      · subst h1; simp [hm]; norm_num
      · subst h2; simp [Ne.symm hm]; norm_num
      · simp [h1, h2]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    by_cases hσ : σ₁ = σ₂
    · left; rw [ite_eq_left hσ]; norm_num
    · right; rw [ite_eq_right hσ]; norm_num

private lemma schlafliUV_dist_sq (s : Finset (Fin 6)) (σ : Bool) (m : Fin 6) :
    dist (schlafliU s) (schlafliV σ m) ^ 2 = 2 ∨ dist (schlafliU s) (schlafliV σ m) ^ 2 = 4 := by
  rw [euclidean_dist_sq, Fin.sum_univ_castSucc, schlafliU_last, schlafliV_last]
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlast : (0 - if σ then Real.sqrt 2 / 2 else -(Real.sqrt 2 / 2)) ^ 2 = 1 / 2 := by
    cases σ <;> simp <;> nlinarith [hsq2]
  rw [hlast]
  have hterm : ∀ k : Fin 6,
      (schlafliU s k.castSucc - schlafliV σ m k.castSucc) ^ 2 =
        (1 / 4 : ℝ) + 2 * (if k ∈ s ∧ k = m then 1 else 0) := by
    intro k; rw [schlafliU_castSucc, schlafliV_castSucc]
    by_cases h2 : k = m
    · subst h2
      by_cases h1 : k ∈ s <;> simp [h1] <;> norm_num
    · by_cases h1 : k ∈ s <;> simp [h1, h2] <;> norm_num
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Finset.sum_boole]
  have hcm : (Finset.univ.filter fun k : Fin 6 => k ∈ s ∧ k = m).card =
      if m ∈ s then 1 else 0 := by
    by_cases hm : m ∈ s
    · have : (Finset.univ.filter fun k : Fin 6 => k ∈ s ∧ k = m) = {m} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hm, h⟩⟩
      rw [this, Finset.card_singleton, ite_eq_left hm]
    · have : (Finset.univ.filter fun k : Fin 6 => k ∈ s ∧ k = m) = ∅ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]; intro hks hkm; exact hm (hkm ▸ hks)
      rw [this, Finset.card_empty, ite_eq_right hm]
  rw [hcm]
  by_cases hm : m ∈ s
  · right; rw [ite_eq_left hm]; norm_num
  · left; rw [ite_eq_right hm]; norm_num

private lemma schlafliU_center_dist_sq {s : Finset (Fin 6)} (hs : s.card = 2) :
    dist (schlafliU s) schlafliCenter ^ 2 = 4 / 3 := by
  rw [euclidean_dist_sq, Fin.sum_univ_castSucc, schlafliU_last, schlafliCenter_last]
  have h0 : ((0 : ℝ) - 0) ^ 2 = 0 := by norm_num
  rw [h0, add_zero]
  have hterm : ∀ k : Fin 6,
      (schlafliU s k.castSucc - schlafliCenter k.castSucc) ^ 2 =
        (1 / 9 : ℝ) + (1 / 3 : ℝ) * (if k ∈ s then 1 else 0) := by
    intro k; rw [schlafliU_castSucc, schlafliCenter_castSucc]
    by_cases hk : k ∈ s <;> simp [hk] <;> norm_num
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hs]
  norm_num

private lemma schlafliV_center_dist_sq (σ : Bool) (m : Fin 6) :
    dist (schlafliV σ m) schlafliCenter ^ 2 = 4 / 3 := by
  rw [euclidean_dist_sq, Fin.sum_univ_castSucc, schlafliV_last, schlafliCenter_last]
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlast : ((if σ then Real.sqrt 2 / 2 else -(Real.sqrt 2 / 2)) - 0) ^ 2 = 1 / 2 := by
    cases σ <;> simp <;> nlinarith [hsq2]
  rw [hlast]
  have hterm : ∀ k : Fin 6,
      (schlafliV σ m k.castSucc - schlafliCenter k.castSucc) ^ 2 =
        (1 / 36 : ℝ) + (2 / 3 : ℝ) * (if k = m then 1 else 0) := by
    intro k; rw [schlafliV_castSucc, schlafliCenter_castSucc]
    by_cases hk : k = m <;> simp [hk] <;> norm_num
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  norm_num

/-- The 27 vertices of the Schläfli polytope `2_{21}` in the 6D hyperplane `∑_{k < 6} x_k = 2`
of `ℝ^7`. -/
private noncomputable def schlafli27 : Finset (ℝ^7) :=
  ((Finset.univ : Finset (Fin 6)).powersetCard 2).image schlafliU ∪
  (Finset.univ : Finset (Bool × Fin 6)).image (fun p => schlafliV p.1 p.2)

private lemma schlafli27_disjoint :
    Disjoint
      (((Finset.univ : Finset (Fin 6)).powersetCard 2).image schlafliU)
      ((Finset.univ : Finset (Bool × Fin 6)).image (fun p => schlafliV p.1 p.2)) := by
  rw [Finset.disjoint_left]
  intro x hxU hxV
  rcases Finset.mem_image.mp hxU with ⟨s, _, rfl⟩
  rcases Finset.mem_image.mp hxV with ⟨⟨σ, m⟩, _, hm⟩
  have hlast : schlafliV σ m (Fin.last 6) = schlafliU s (Fin.last 6) :=
    congrFun (congrArg (WithLp.equiv 2 (Fin 7 → ℝ)) hm) (Fin.last 6)
  rw [schlafliV_last, schlafliU_last] at hlast
  have hpos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  cases σ <;> simp only [↓reduceIte, Bool.false_eq_true] at hlast <;> linarith

private theorem schlafli27_card : schlafli27.card = 27 := by
  rw [schlafli27, Finset.card_union_of_disjoint schlafli27_disjoint,
    Finset.card_image_of_injective _ schlafliU_injective,
    Finset.card_image_of_injective _ schlafliV_injective,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  decide

private theorem schlafli27_two_dist_sq :
    ∀ x ∈ schlafli27, ∀ y ∈ schlafli27, x ≠ y → dist x y ^ 2 = 2 ∨ dist x y ^ 2 = 4 := by
  intro x hx y hy hxy
  rw [schlafli27, Finset.mem_union] at hx hy
  rcases hx with hxU | hxV <;> rcases hy with hyU | hyV
  · rcases Finset.mem_image.mp hxU with ⟨s, hs, rfl⟩
    rcases Finset.mem_image.mp hyU with ⟨t, ht, rfl⟩
    exact schlafliUU_dist_sq (Finset.mem_powersetCard.mp hs).2
      (Finset.mem_powersetCard.mp ht).2 (fun h => hxy (congrArg schlafliU h))
  · rcases Finset.mem_image.mp hxU with ⟨s, _, rfl⟩
    rcases Finset.mem_image.mp hyV with ⟨⟨σ, m⟩, _, rfl⟩
    exact schlafliUV_dist_sq s σ m
  · rcases Finset.mem_image.mp hxV with ⟨⟨σ, m⟩, _, rfl⟩
    rcases Finset.mem_image.mp hyU with ⟨s, _, rfl⟩
    rw [dist_comm]
    exact schlafliUV_dist_sq s σ m
  · rcases Finset.mem_image.mp hxV with ⟨⟨σ₁, m₁⟩, _, rfl⟩
    rcases Finset.mem_image.mp hyV with ⟨⟨σ₂, m₂⟩, _, rfl⟩
    exact schlafliVV_dist_sq σ₁ σ₂ m₁ m₂ (fun h => hxy (by cases h; rfl))

private theorem schlafli27_spherical :
    ∀ x ∈ schlafli27, dist x schlafliCenter ^ 2 = 4 / 3 := by
  intro x hx
  rw [schlafli27, Finset.mem_union] at hx
  rcases hx with hxU | hxV
  · rcases Finset.mem_image.mp hxU with ⟨s, hs, rfl⟩
    exact schlafliU_center_dist_sq (Finset.mem_powersetCard.mp hs).2
  · rcases Finset.mem_image.mp hxV with ⟨⟨σ, m⟩, _, rfl⟩
    exact schlafliV_center_dist_sq σ m

private theorem exists_isosceles_R6_28 :
    ∃ A : Set (ℝ^6), A.IsIsosceles ∧ A.ncard = 28 := by
  have hc_not_mem : schlafliCenter ∉ schlafli27 := by
    intro hc
    have h0 := schlafli27_spherical schlafliCenter hc
    rw [dist_self] at h0
    norm_num at h0
  let S28 : Finset (ℝ^7) := insert schlafliCenter schlafli27
  have hS28_card : S28.card = 28 := by
    rw [Finset.card_insert_of_notMem hc_not_mem, schlafli27_card]
  have hS28_ne : S28.Nonempty := Finset.insert_nonempty _ _
  have hS28_hyp : ∀ x ∈ S28, inner ℝ schlafliNormal x = 2 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx27
    · exact schlafliCenter_hyp
    · rw [schlafli27, Finset.mem_union] at hx27
      rcases hx27 with hxU | hxV
      · rcases Finset.mem_image.mp hxU with ⟨s, hs, rfl⟩
        exact schlafliU_hyp (Finset.mem_powersetCard.mp hs).2
      · rcases Finset.mem_image.mp hxV with ⟨⟨σ, m⟩, _, rfl⟩
        exact schlafliV_hyp σ m
  have hS28_iso : (S28 : Set (ℝ^7)).Triplewise (IsIsosceles · · ·) := by
    have hcoe : (S28 : Set (ℝ^7)) = insert schlafliCenter (schlafli27 : Set (ℝ^7)) :=
      Finset.coe_insert _ _
    rw [hcoe]
    exact triplewise_isIsosceles_insert_center
      (triplewise_isIsosceles_of_two_dist_sq schlafli27_two_dist_sq)
      schlafli27_spherical
  obtain ⟨A, hA_iso, hA_card⟩ :=
    exists_isosceles_of_hyperplane_finset schlafliNormal_ne_zero S28 hS28_ne hS28_hyp hS28_iso
  exact ⟨A, hA_iso, hA_card.trans hS28_card⟩

public theorem R6_lower_proved :
    ∃ m ∈ {(A.ncard) | (A : Set (ℝ^6)) (_hA : A.IsIsosceles)}, 28 ≤ m := by
  obtain ⟨A, hA, hcard⟩ := exists_isosceles_R6_28
  exact ⟨A.ncard, ⟨A, hA, rfl⟩, by omega⟩

end Erdos503Lower
