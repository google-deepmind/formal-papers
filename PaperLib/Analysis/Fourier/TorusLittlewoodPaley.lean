module

public import PaperLib.Analysis.Fourier.TorusDyadicSquare
public import PaperLib.Analysis.Fourier.VectorTorusTransference

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Sharp Multidimensional Littlewood--Paley Inequality on $\mathbb{T}^d$

Proves the $d$-dimensional sharp dyadic reverse Littlewood--Paley inequality
`UnitAddTorus.exists_eLpNorm_vectorTrigPoly_dyadicBox_le` on `UnitAddTorus (Fin d)` uniformly in
the complex Hilbert space `H : Type u` for $1 < q < \infty$, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `UnitAddTorus.exists_eLpNorm_vectorTrigPoly_dyadicBox_le`: multidimensional sharp dyadic reverse
  Littlewood--Paley inequality on `UnitAddTorus (Fin d)` for $1 < q < \infty$.

## References

* Moritz Moeller, *Gelfand and sampling numbers of weighted Wiener spaces*, arXiv:2611.12558
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Complex Filter
open scoped BigOperators ENNReal NNReal Topology

namespace UnitAddTorus

section Helpers

private lemma continuous_sum_apply {α M ι : Type*} [TopologicalSpace α] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_sum_vectorTrigPoly {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {ι : Type*} (S : Finset ι) (box : ι → Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → H) :
    Continuous (fun x : UnitAddTorus (Fin d) ↦ ∑ j ∈ S, vectorTrigPoly (box j) c x) :=
  continuous_sum_apply S fun j _ ↦ continuous_vectorTrigPoly (box j) c

private lemma continuous_sqrt_sum_vectorTrigPoly {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {ι : Type*} (S : Finset ι) (box : ι → Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → H) :
    Continuous (fun x : UnitAddTorus (Fin d) ↦
      √(∑ j ∈ S, ‖vectorTrigPoly (box j) c x‖ ^ 2)) :=
  Continuous.sqrt
    (continuous_sum_apply S fun j _ ↦ (continuous_vectorTrigPoly (box j) c).norm.pow 2)

private lemma eLpNorm_eq_eLpNorm_cons_prod {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {q : ℝ≥0∞} {f : UnitAddTorus (Fin (d + 1)) → E} (hf : Continuous f) :
    eLpNorm f q volume = eLpNorm (fun p : UnitAddCircle × UnitAddTorus (Fin d) ↦
      f (Fin.cons p.1 p.2)) q (volume.prod volume) := by
  let e : UnitAddTorus (Fin (d + 1)) ≃ᵐ UnitAddCircle × UnitAddTorus (Fin d) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ UnitAddCircle) 0
  have he : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ UnitAddCircle) 0
  have h := eLpNorm_comp_measurePreserving (p := q) hf.aestronglyMeasurable he.symm
  rw [Measure.volume_eq_prod] at h
  have hcomp : f ∘ e.symm = fun p : UnitAddCircle × UnitAddTorus (Fin d) ↦
      f (Fin.cons p.1 p.2) := funext fun ⟨u, v⟩ ↦ by simp [e]
  rwa [hcomp, eq_comm] at h

private lemma eLpNorm_circle_eq_torusOne {E : Type*} [NormedAddCommGroup E] {q : ℝ≥0∞}
    {f : UnitAddCircle → E} (hf : Continuous f) :
    eLpNorm f q volume = eLpNorm (fun y : UnitAddTorus (Fin 1) ↦ f (y 0)) q volume := by
  let e₁ : UnitAddTorus (Fin 1) ≃ᵐ UnitAddCircle :=
    MeasurableEquiv.funUnique (Fin 1) UnitAddCircle
  have he₁ : MeasurePreserving e₁ volume volume := volume_preserving_funUnique (Fin 1) UnitAddCircle
  exact (eLpNorm_comp_measurePreserving (p := q) hf.aestronglyMeasurable he₁).symm

private def dyadicBox {d : ℕ} (j : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i ↦ signedSegIcc (j i)

private lemma mem_dyadicBox {d : ℕ} {j k : Fin d → ℤ} :
    k ∈ dyadicBox j ↔ ∀ i, k i ∈ signedSegIcc (j i) := by
  simp [dyadicBox]

private lemma eq_of_mem_dyadicBox {d : ℕ} {j₁ j₂ k : Fin d → ℤ} (h₁ : k ∈ dyadicBox j₁)
    (h₂ : k ∈ dyadicBox j₂) : j₁ = j₂ := by
  ext i; by_contra hne
  exact Finset.disjoint_left.1 (disjoint_signedSegIcc hne)
    (mem_dyadicBox.1 h₁ i) (mem_dyadicBox.1 h₂ i)

private lemma fin_cons_inj {d : ℕ} {α : Type*} {a₁ a₂ : α} {b₁ b₂ : Fin d → α}
    (h : Fin.cons (α := fun _ ↦ α) a₁ b₁ = Fin.cons (α := fun _ ↦ α) a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨by simpa using congrFun h 0, funext fun i ↦ by simpa using congrFun h i.succ⟩

private lemma eq_cons_of_tail_eq {d : ℕ} {j : Fin (d + 1) → ℤ} {n : ℤ} {j' : Fin d → ℤ}
    (h0 : j 0 = n) (ht : Fin.tail j = j') : j = Fin.cons n j' := by
  ext m
  refine Fin.cases (by simpa using h0) (fun m' ↦ ?_) m
  simpa [Fin.tail] using congrFun ht m'

private lemma mem_box_iff_cons {d : ℕ} {box : (Fin (d + 1) → ℤ) → Finset (Fin (d + 1) → ℤ)}
    (hbox : ∀ j k, k ∈ box j ↔ ∀ i, k i ∈ signedSegIcc (j i)) (j k : Fin (d + 1) → ℤ) :
    k ∈ box j ↔ k 0 ∈ signedSegIcc (j 0) ∧ Fin.tail k ∈ dyadicBox (Fin.tail j) := by
  rw [hbox, mem_dyadicBox]
  exact ⟨fun hk ↦ ⟨hk 0, fun i ↦ hk i.succ⟩, fun ⟨h0, ht⟩ ↦ Fin.cases h0 ht⟩

private lemma vectorTrigPoly_box_cons {d : ℕ} {H : Type*} [NormedAddCommGroup H] [Module ℂ H]
    {box : (Fin (d + 1) → ℤ) → Finset (Fin (d + 1) → ℤ)}
    (hbox : ∀ j k, k ∈ box j ↔ ∀ i, k i ∈ signedSegIcc (j i)) (j : Fin (d + 1) → ℤ)
    (c : (Fin (d + 1) → ℤ) → H) (x₀ : UnitAddCircle) (x' : UnitAddTorus (Fin d)) :
    vectorTrigPoly (box j) c (Fin.cons x₀ x') =
      ∑ k₀ ∈ signedSegIcc (j 0), AddCircle.fourier k₀ x₀ •
        ∑ k' ∈ dyadicBox (Fin.tail j), mFourier k' x' • c (Fin.cons k₀ k') := by
  rw [vectorTrigPoly_apply]
  have hbij : ∑ k ∈ box j, mFourier k (Fin.cons x₀ x') • c k =
      ∑ p ∈ signedSegIcc (j 0) ×ˢ dyadicBox (Fin.tail j),
        mFourier (Fin.cons p.1 p.2) (Fin.cons x₀ x') • c (Fin.cons p.1 p.2) := by
    symm
    refine Finset.sum_bij (fun p _ ↦ Fin.cons p.1 p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨k₀, k'⟩ hp; rw [Finset.mem_product] at hp
      exact (mem_box_iff_cons hbox j _).2 hp
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      obtain ⟨rfl, rfl⟩ := fin_cons_inj h; rfl
    · intro k hk; obtain ⟨h0, ht⟩ := (mem_box_iff_cons hbox j k).1 hk
      exact ⟨(k 0, Fin.tail k), Finset.mem_product.2 ⟨h0, ht⟩, Fin.cons_self_tail k⟩
  rw [hbij, Finset.sum_product]
  refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  simp [mFourier, Fin.prod_univ_succ, smul_smul]

private def slice1DSupport {d : ℕ} (S : Finset (Fin (d + 1) → ℤ)) : Finset (Fin 1 → ℤ) :=
  (S.biUnion fun j ↦ signedSegIcc (j 0)).image (fun (k₀ : ℤ) (_ : Fin 1) ↦ k₀)

private def slice1DCoeff {d : ℕ} {H : Type*} [NormedAddCommGroup H] [Module ℂ H]
    (S : Finset (Fin (d + 1) → ℤ)) (c : (Fin (d + 1) → ℤ) → H) (x' : UnitAddTorus (Fin d))
    (k₁ : Fin 1 → ℤ) : H :=
  ∑ j ∈ S.filter (fun j ↦ k₁ 0 ∈ signedSegIcc (j 0)),
    ∑ k' ∈ dyadicBox (Fin.tail j), mFourier k' x' • c (Fin.cons (k₁ 0) k')

private lemma slice1D_term_eq {d : ℕ} {H : Type*} [NormedAddCommGroup H] [Module ℂ H]
    (S : Finset (Fin (d + 1) → ℤ)) {box : (Fin (d + 1) → ℤ) → Finset (Fin (d + 1) → ℤ)}
    (hbox : ∀ j k, k ∈ box j ↔ ∀ i, k i ∈ signedSegIcc (j i)) (c : (Fin (d + 1) → ℤ) → H)
    (x' : UnitAddTorus (Fin d)) {n : ℤ} (hn : n ∈ S.image (· 0)) (y : UnitAddTorus (Fin 1)) :
    vectorTrigPoly ((slice1DSupport S).filter fun k₁ ↦ k₁ 0 ∈ signedSegIcc n)
        (slice1DCoeff S c x') y =
      ∑ j ∈ S.filter (fun j ↦ j 0 = n), vectorTrigPoly (box j) c (Fin.cons (y 0) x') := by
  have hfilt : (slice1DSupport S).filter (fun k₁ ↦ k₁ 0 ∈ signedSegIcc n) =
      (signedSegIcc n).image (fun (k₀ : ℤ) (_ : Fin 1) ↦ k₀) := by
    ext k₁; simp only [slice1DSupport, Finset.mem_filter, Finset.mem_image, Finset.mem_biUnion]
    refine ⟨by rintro ⟨⟨k₀, _, rfl⟩, hk₁⟩; exact ⟨k₀, hk₁, rfl⟩, ?_⟩
    rintro ⟨k₀, hk₀, rfl⟩
    obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.1 hn
    exact ⟨⟨k₀, ⟨j, hjS, hk₀⟩, rfl⟩, hk₀⟩
  rw [vectorTrigPoly_apply, hfilt, Finset.sum_image (fun a _ b _ h ↦ congrFun h 0)]
  have hinner : ∑ k₀ ∈ signedSegIcc n, mFourier (fun _ : Fin 1 ↦ k₀) y •
      slice1DCoeff S c x' (fun _ ↦ k₀) =
      ∑ k₀ ∈ signedSegIcc n, ∑ j ∈ S.filter (fun j ↦ j 0 = n),
        AddCircle.fourier k₀ (y 0) • ∑ k' ∈ dyadicBox (Fin.tail j),
          mFourier k' x' • c (Fin.cons k₀ k') := by
    refine Finset.sum_congr rfl fun k₀ hk₀ ↦ ?_
    have hjfilt : S.filter (fun j ↦ k₀ ∈ signedSegIcc (j 0)) = S.filter (fun j ↦ j 0 = n) := by
      ext j; simp only [Finset.mem_filter, and_congr_right_iff]; intro _
      exact ⟨fun hkj ↦ by_contra fun hne ↦
        Finset.disjoint_left.1 (disjoint_signedSegIcc hne) hkj hk₀, fun hjn ↦ hjn ▸ hk₀⟩
    simp only [slice1DCoeff, hjfilt, Finset.smul_sum]
    rw [show mFourier (fun _ : Fin 1 ↦ k₀) y = AddCircle.fourier k₀ (y 0) by simp [mFourier]]
  rw [hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [← (Finset.mem_filter.1 hj).2, vectorTrigPoly_box_cons hbox j c (y 0) x']

private def sliceCoeff {d : ℕ} {H : Type*} [NormedAddCommGroup H] [Module ℂ H]
    (S : Finset (Fin (d + 1) → ℤ)) (e₀ : S.image (· 0) ≃ Fin (S.image (· 0)).card)
    (c : (Fin (d + 1) → ℤ) → H) (x₀ : UnitAddCircle) (k' : Fin d → ℤ) :
    PiLp 2 (fun _ : Fin (S.image (· 0)).card ↦ H) :=
  WithLp.toLp 2 fun i ↦
    let n : ℤ := (e₀.symm i).val
    ∑ _ ∈ S.filter (fun j ↦ j 0 = n ∧ k' ∈ dyadicBox (Fin.tail j)),
      ∑ k₀ ∈ signedSegIcc n, AddCircle.fourier k₀ x₀ • c (Fin.cons k₀ k')

private lemma vectorTrigPoly_sliceCoeff_apply {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [Module ℂ H] (S : Finset (Fin (d + 1) → ℤ))
    (e₀ : S.image (· 0) ≃ Fin (S.image (· 0)).card)
    {box : (Fin (d + 1) → ℤ) → Finset (Fin (d + 1) → ℤ)}
    (hbox : ∀ j k, k ∈ box j ↔ ∀ i, k i ∈ signedSegIcc (j i)) (c : (Fin (d + 1) → ℤ) → H)
    (x₀ : UnitAddCircle) (x' : UnitAddTorus (Fin d)) (j' : Fin d → ℤ)
    (i : Fin (S.image (· 0)).card) :
    (vectorTrigPoly (dyadicBox j') (sliceCoeff S e₀ c x₀) x') i =
      if Fin.cons (e₀.symm i).val j' ∈ S then
        vectorTrigPoly (box (Fin.cons (e₀.symm i).val j')) c (Fin.cons x₀ x')
      else 0 := by
  rw [vectorTrigPoly_apply]
  have heval : (∑ k' ∈ dyadicBox j', mFourier k' x' • sliceCoeff S e₀ c x₀ k') i =
      ∑ k' ∈ dyadicBox j', mFourier k' x' • (sliceCoeff S e₀ c x₀ k') i := by
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply]
  rw [heval]
  split_ifs with hmem
  · set n : ℤ := (e₀.symm i).val
    have hfilt (k' : Fin d → ℤ) (hk' : k' ∈ dyadicBox j') :
        S.filter (fun j ↦ j 0 = n ∧ k' ∈ dyadicBox (Fin.tail j)) = {Fin.cons n j'} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨_, hj0, hkj⟩ ↦ eq_cons_of_tail_eq hj0 (eq_of_mem_dyadicBox hkj hk'),
        fun h ↦ h ▸ ⟨hmem, rfl, by simpa [Fin.tail] using hk'⟩⟩
    have hsum : ∑ k' ∈ dyadicBox j', mFourier k' x' • (sliceCoeff S e₀ c x₀ k') i =
        ∑ k' ∈ dyadicBox j', ∑ k₀ ∈ signedSegIcc n,
          AddCircle.fourier k₀ x₀ • (mFourier k' x' • c (Fin.cons k₀ k')) := by
      refine Finset.sum_congr rfl fun k' hk' ↦ ?_
      simp only [sliceCoeff, n, hfilt k' hk', Finset.sum_singleton, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k₀ _ ↦ by rw [smul_smul, mul_comm, ← smul_smul]
    rw [hsum, Finset.sum_comm, vectorTrigPoly_box_cons hbox (Fin.cons n j') c x₀ x']
    simp only [Fin.cons_zero, Fin.tail_cons]
    exact Finset.sum_congr rfl fun k₀ _ ↦ by rw [Finset.smul_sum]
  · refine Finset.sum_eq_zero fun k' hk' ↦ ?_
    have hempty : S.filter (fun j ↦ j 0 = (e₀.symm i).val ∧ k' ∈ dyadicBox (Fin.tail j)) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun j hj ⟨hj0, hkj⟩ ↦
        hmem (eq_cons_of_tail_eq hj0 (eq_of_mem_dyadicBox hkj hk') ▸ hj)
    simp only [sliceCoeff, hempty, Finset.sum_empty, smul_zero]

private lemma norm_sum_sliceCoeff_eq {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (S : Finset (Fin (d + 1) → ℤ))
    (e₀ : S.image (· 0) ≃ Fin (S.image (· 0)).card)
    {box : (Fin (d + 1) → ℤ) → Finset (Fin (d + 1) → ℤ)}
    (hbox : ∀ j k, k ∈ box j ↔ ∀ i, k i ∈ signedSegIcc (j i)) (c : (Fin (d + 1) → ℤ) → H)
    (x₀ : UnitAddCircle) (x' : UnitAddTorus (Fin d)) :
    ‖∑ j' ∈ S.image Fin.tail, vectorTrigPoly (dyadicBox j') (sliceCoeff S e₀ c x₀) x'‖ =
      √(∑ n ∈ S.image (· 0),
        ‖∑ j ∈ S.filter (fun j ↦ j 0 = n), vectorTrigPoly (box j) c (Fin.cons x₀ x')‖ ^ 2) := by
  rw [PiLp.norm_eq_of_L2]; congr 1
  have hcoord (i : Fin (S.image (· 0)).card) :
      (∑ j' ∈ S.image Fin.tail, vectorTrigPoly (dyadicBox j') (sliceCoeff S e₀ c x₀) x') i =
        ∑ j ∈ S.filter (fun j ↦ j 0 = (e₀.symm i).val),
          vectorTrigPoly (box j) c (Fin.cons x₀ x') := by
    simp only [WithLp.ofLp_sum, Finset.sum_apply, vectorTrigPoly_sliceCoeff_apply S e₀ hbox]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun j' _ ↦ Fin.cons (e₀.symm i).val j')
      (fun _ hj' ↦ Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hj').2, rfl⟩)
      (fun _ _ _ _ h ↦ (fin_cons_inj h).2) ?_ (fun _ _ ↦ rfl)
    intro j hj; obtain ⟨hjS, hj0⟩ := Finset.mem_filter.1 hj
    have hcon : Fin.cons (e₀.symm i).val (Fin.tail j) = j := eq_cons_of_tail_eq hj0 rfl |>.symm
    exact ⟨Fin.tail j, Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨j, hjS, rfl⟩,
      hcon.symm ▸ hjS⟩, hcon⟩
  simp_rw [hcoord]
  rw [Fintype.sum_equiv e₀.symm _ (fun t : S.image (· 0) ↦
    ‖∑ j ∈ S.filter (fun j ↦ j 0 = t.val), vectorTrigPoly (box j) c (Fin.cons x₀ x')‖ ^ 2)
    (fun _ ↦ rfl)]
  exact Finset.sum_coe_sort (S.image (· 0)) fun n ↦
    ‖∑ j ∈ S.filter (fun j ↦ j 0 = n), vectorTrigPoly (box j) c (Fin.cons x₀ x')‖ ^ 2

private lemma sqrt_sum_norm_sq_sliceCoeff_eq {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (S : Finset (Fin (d + 1) → ℤ))
    (e₀ : S.image (· 0) ≃ Fin (S.image (· 0)).card)
    {box : (Fin (d + 1) → ℤ) → Finset (Fin (d + 1) → ℤ)}
    (hbox : ∀ j k, k ∈ box j ↔ ∀ i, k i ∈ signedSegIcc (j i)) (c : (Fin (d + 1) → ℤ) → H)
    (x₀ : UnitAddCircle) (x' : UnitAddTorus (Fin d)) :
    √(∑ j' ∈ S.image Fin.tail,
        ‖vectorTrigPoly (dyadicBox j') (sliceCoeff S e₀ c x₀) x'‖ ^ 2) =
      √(∑ j ∈ S, ‖vectorTrigPoly (box j) c (Fin.cons x₀ x')‖ ^ 2) := by
  congr 1
  have hsq (p : Prop) [Decidable p] (r : ℝ) : (if p then r else 0) ^ 2 =
    if p then r ^ 2 else 0 := by
    split_ifs <;> simp
  have hterm (j' : Fin d → ℤ) :
      ‖vectorTrigPoly (dyadicBox j') (sliceCoeff S e₀ c x₀) x'‖ ^ 2 =
        ∑ n ∈ S.image (· 0), if Fin.cons n j' ∈ S then
          ‖vectorTrigPoly (box (Fin.cons n j')) c (Fin.cons x₀ x')‖ ^ 2 else 0 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp_rw [vectorTrigPoly_sliceCoeff_apply S e₀ hbox, apply_ite norm, norm_zero, hsq]
    rw [Fintype.sum_equiv e₀.symm _ (fun t : S.image (· 0) ↦ if Fin.cons t.val j' ∈ S then
      ‖vectorTrigPoly (box (Fin.cons t.val j')) c (Fin.cons x₀ x')‖ ^ 2 else 0) (fun _ ↦ rfl)]
    exact Finset.sum_coe_sort (S.image (· 0)) fun n ↦
      if Fin.cons n j' ∈ S then ‖vectorTrigPoly (box (Fin.cons n j')) c (Fin.cons x₀ x')‖ ^ 2
      else 0
  simp_rw [hterm]
  rw [Finset.sum_comm, ← Finset.sum_product', ← Finset.sum_filter]
  refine Finset.sum_bij (fun p _ ↦ Fin.cons p.1 p.2)
    (fun _ hp ↦ (Finset.mem_filter.1 hp).2) ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; obtain ⟨rfl, rfl⟩ := fin_cons_inj h; rfl
  · intro j hj
    refine ⟨(j 0, Fin.tail j), Finset.mem_filter.2 ⟨Finset.mem_product.2
      ⟨Finset.mem_image.2 ⟨j, hj, rfl⟩, Finset.mem_image.2 ⟨j, hj, rfl⟩⟩, ?_⟩,
      Fin.cons_self_tail j⟩
    rw [Fin.cons_self_tail]; exact hj

private def sliceG {d : ℕ} {H : Type*} [NormedAddCommGroup H] [Module ℂ H]
    (S : Finset (Fin (d + 1) → ℤ)) (box : (Fin (d + 1) → ℤ) → Finset (Fin (d + 1) → ℤ))
    (c : (Fin (d + 1) → ℤ) → H) (x₀ : UnitAddCircle) (x' : UnitAddTorus (Fin d)) : ℝ :=
  √(∑ n ∈ S.image (· 0),
    ‖∑ j ∈ S.filter (fun j ↦ j 0 = n), vectorTrigPoly (box j) c (Fin.cons x₀ x')‖ ^ 2)

private lemma continuous_cons_prod {d : ℕ} :
    Continuous (fun p : UnitAddCircle × UnitAddTorus (Fin d) ↦
      Fin.cons (α := fun _ : Fin (d + 1) ↦ UnitAddCircle) p.1 p.2) :=
  continuous_pi fun i ↦
    Fin.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd) i

private lemma continuous_sliceG_of {α : Type*} [TopologicalSpace α] {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] (S : Finset (Fin (d + 1) → ℤ))
    (box : (Fin (d + 1) → ℤ) → Finset (Fin (d + 1) → ℤ)) (c : (Fin (d + 1) → ℤ) → H)
    {f₀ : α → UnitAddCircle} (hf₀ : Continuous f₀) {f' : α → UnitAddTorus (Fin d)}
    (hf' : Continuous f') : Continuous (fun a ↦ sliceG S box c (f₀ a) (f' a)) := by
  refine Continuous.sqrt (continuous_sum_apply (S.image (· 0)) fun n _ ↦ Continuous.pow ?_ 2)
  have hcons : Continuous fun a ↦
      Fin.cons (α := fun _ : Fin (d + 1) ↦ UnitAddCircle) (f₀ a) (f' a) :=
    continuous_pi fun i ↦ Fin.cases hf₀ (fun j ↦ (continuous_apply j).comp hf') i
  exact ((continuous_sum_vectorTrigPoly (S.filter (fun j ↦ j 0 = n)) box c).comp hcons).norm

private lemma eLpNorm_slice_1D {d : ℕ} {q : ℝ≥0∞} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {C₁ : ℝ≥0}
    (hC₁ : ∀ (S₁ : Finset ℤ) (s : Finset (Fin 1 → ℤ)) (c₁ : (Fin 1 → ℤ) → H),
      eLpNorm (fun x : UnitAddTorus (Fin 1) ↦
        ∑ n ∈ S₁, vectorTrigPoly (s.filter fun k ↦ k 0 ∈ signedSegIcc n) c₁ x) q volume ≤
      (C₁ : ℝ≥0∞) * eLpNorm (fun x : UnitAddTorus (Fin 1) ↦ √(∑ n ∈ S₁,
        ‖vectorTrigPoly (s.filter fun k ↦ k 0 ∈ signedSegIcc n) c₁ x‖ ^ 2)) q volume)
    (S : Finset (Fin (d + 1) → ℤ)) (box : (Fin (d + 1) → ℤ) → Finset (Fin (d + 1) → ℤ))
    (hbox : ∀ j k, k ∈ box j ↔ ∀ i, k i ∈ signedSegIcc (j i)) (c : (Fin (d + 1) → ℤ) → H)
    (x' : UnitAddTorus (Fin d)) :
    eLpNorm (fun x₀ : UnitAddCircle ↦
        ∑ j ∈ S, vectorTrigPoly (box j) c (Fin.cons x₀ x')) q volume ≤
      (C₁ : ℝ≥0∞) * eLpNorm (fun x₀ : UnitAddCircle ↦ sliceG S box c x₀ x') q volume := by
  have hF_cont : Continuous (fun x₀ : UnitAddCircle ↦
      ∑ j ∈ S, vectorTrigPoly (box j) c (Fin.cons x₀ x')) :=
    (continuous_sum_vectorTrigPoly S box c).comp
      (continuous_cons_prod.comp (continuous_id.prodMk continuous_const))
  have hG_cont : Continuous (fun x₀ : UnitAddCircle ↦ sliceG S box c x₀ x') :=
    continuous_sliceG_of S box c continuous_id continuous_const
  have hF_1D : (fun y : UnitAddTorus (Fin 1) ↦
      ∑ j ∈ S, vectorTrigPoly (box j) c (Fin.cons (y 0) x')) =
        fun y ↦ ∑ n ∈ S.image (· 0), vectorTrigPoly ((slice1DSupport S).filter
          fun k₁ ↦ k₁ 0 ∈ signedSegIcc n) (slice1DCoeff S c x') y := by
    ext y
    rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := S.image (· 0)) (g := fun j ↦ j 0)
      (fun j hj ↦ Finset.mem_image.2 ⟨j, hj, rfl⟩)]
    exact Finset.sum_congr rfl fun n hn ↦ (slice1D_term_eq S hbox c x' hn y).symm
  have hG_1D : (fun y : UnitAddTorus (Fin 1) ↦ sliceG S box c (y 0) x') =
      fun y ↦ √(∑ n ∈ S.image (· 0),
        ‖vectorTrigPoly ((slice1DSupport S).filter fun k₁ ↦ k₁ 0 ∈ signedSegIcc n)
          (slice1DCoeff S c x') y‖ ^ 2) := by
    ext y; dsimp only [sliceG]; congr 1
    exact Finset.sum_congr rfl fun n hn ↦ congrArg (‖·‖ ^ 2)
      (slice1D_term_eq S hbox c x' hn y).symm
  rw [eLpNorm_circle_eq_torusOne hF_cont, eLpNorm_circle_eq_torusOne hG_cont, hF_1D, hG_1D]
  exact hC₁ (S.image (· 0)) (slice1DSupport S) (slice1DCoeff S c x')

private lemma eLpNorm_succ_le_sliceG {d : ℕ} {q : ℝ≥0∞} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {C₁ : ℝ≥0}
    (hC₁ : ∀ (S₁ : Finset ℤ) (s : Finset (Fin 1 → ℤ)) (c₁ : (Fin 1 → ℤ) → H),
      eLpNorm (fun x : UnitAddTorus (Fin 1) ↦
        ∑ n ∈ S₁, vectorTrigPoly (s.filter fun k ↦ k 0 ∈ signedSegIcc n) c₁ x) q volume ≤
      (C₁ : ℝ≥0∞) * eLpNorm (fun x : UnitAddTorus (Fin 1) ↦ √(∑ n ∈ S₁,
        ‖vectorTrigPoly (s.filter fun k ↦ k 0 ∈ signedSegIcc n) c₁ x‖ ^ 2)) q volume)
    (S : Finset (Fin (d + 1) → ℤ)) (box : (Fin (d + 1) → ℤ) → Finset (Fin (d + 1) → ℤ))
    (hbox : ∀ j k, k ∈ box j ↔ ∀ i, k i ∈ signedSegIcc (j i)) (c : (Fin (d + 1) → ℤ) → H) :
    eLpNorm (fun x : UnitAddTorus (Fin (d + 1)) ↦ ∑ j ∈ S, vectorTrigPoly (box j) c x)
        q volume ≤
      (C₁ : ℝ≥0∞) * eLpNorm (fun x₀ : UnitAddCircle ↦
        eLpNorm (fun x' : UnitAddTorus (Fin d) ↦ sliceG S box c x₀ x') q volume) q volume := by
  let F : UnitAddTorus (Fin (d + 1)) → H := fun x ↦ ∑ j ∈ S, vectorTrigPoly (box j) c x
  have hF_cont : Continuous F := continuous_sum_vectorTrigPoly S box c
  have hG_cont : Continuous (fun p : UnitAddCircle × UnitAddTorus (Fin d) ↦
      sliceG S box c p.1 p.2) := continuous_sliceG_of S box c continuous_fst continuous_snd
  have hG_swap_cont : Continuous (fun p : UnitAddTorus (Fin d) × UnitAddCircle ↦
      sliceG S box c p.2 p.1) := continuous_sliceG_of S box c continuous_snd continuous_fst
  have hF_prod_cont : Continuous (fun p : UnitAddCircle × UnitAddTorus (Fin d) ↦
      F (Fin.cons p.1 p.2)) := hF_cont.comp continuous_cons_prod
  have hF_swap_meas : AEStronglyMeasurable (fun p : UnitAddTorus (Fin d) × UnitAddCircle ↦
      F (Fin.cons p.2 p.1)) (volume.prod volume) :=
    (hF_prod_cont.comp continuous_swap).aestronglyMeasurable
  have hF_eq : eLpNorm F q volume =
      eLpNorm (fun x' : UnitAddTorus (Fin d) ↦
        eLpNorm (fun x₀ : UnitAddCircle ↦ F (Fin.cons x₀ x')) q volume) q volume := by
    rw [eLpNorm_eq_eLpNorm_cons_prod hF_cont,
      ← eLpNorm_comp_measurePreserving hF_prod_cont.aestronglyMeasurable
        (Measure.measurePreserving_swap (μ := volume) (ν := volume))]
    change eLpNorm (fun p : UnitAddTorus (Fin d) × UnitAddCircle ↦
      F (Fin.cons p.2 p.1)) q (volume.prod volume) = _
    rw [TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hF_swap_meas]
  calc eLpNorm F q volume
      = eLpNorm (fun x' : UnitAddTorus (Fin d) ↦
          eLpNorm (fun x₀ : UnitAddCircle ↦ F (Fin.cons x₀ x')) q volume) q volume := hF_eq
    _ ≤ eLpNorm (fun x' : UnitAddTorus (Fin d) ↦
          (C₁ : ℝ≥0∞) * eLpNorm (fun x₀ : UnitAddCircle ↦ sliceG S box c x₀ x') q volume)
          q volume :=
        eLpNorm_mono_eNorm hF_swap_meas.eLpNorm_prod_right fun x' ↦ by
          rw [eNorm_eq_self, eNorm_eq_self]; exact eLpNorm_slice_1D hC₁ S box hbox c x'
    _ = (C₁ : ℝ≥0∞) * eLpNorm (fun x' : UnitAddTorus (Fin d) ↦
          eLpNorm (fun x₀ : UnitAddCircle ↦ sliceG S box c x₀ x') q volume) q volume :=
        eLpNorm_const_mul_ennreal hG_swap_cont.aestronglyMeasurable.eLpNorm_prod_right
    _ = (C₁ : ℝ≥0∞) * eLpNorm (fun x₀ : UnitAddCircle ↦
          eLpNorm (fun x' : UnitAddTorus (Fin d) ↦ sliceG S box c x₀ x') q volume) q volume := by
        congr 1
        rw [← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hG_swap_cont.aestronglyMeasurable,
          ← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hG_cont.aestronglyMeasurable]
        have hswap : (fun p : UnitAddTorus (Fin d) × UnitAddCircle ↦ sliceG S box c p.2 p.1) =
            (fun p : UnitAddCircle × UnitAddTorus (Fin d) ↦ sliceG S box c p.1 p.2) ∘
              Prod.swap := funext fun ⟨_, _⟩ ↦ rfl
        rw [hswap]
        exact eLpNorm_comp_measurePreserving (p := q) hG_cont.aestronglyMeasurable
          (Measure.measurePreserving_swap (μ := volume) (ν := volume))

private lemma eLpNorm_sliceG_le_square.{u} {d : ℕ} {q : ℝ≥0∞} {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (S : Finset (Fin (d + 1) → ℤ))
    (box : (Fin (d + 1) → ℤ) → Finset (Fin (d + 1) → ℤ))
    (hbox : ∀ j k, k ∈ box j ↔ ∀ i, k i ∈ signedSegIcc (j i)) (c : (Fin (d + 1) → ℤ) → H)
    {C_d : ℝ≥0}
    (hCd : ∀ (S' : Finset (Fin d → ℤ)) (box' : (Fin d → ℤ) → Finset (Fin d → ℤ)),
      (∀ j k, k ∈ box' j ↔ ∀ i, k i ∈ signedSegIcc (j i)) →
      ∀ (c' : (Fin d → ℤ) → PiLp 2 (fun _ : Fin (S.image (· 0)).card ↦ H)),
      eLpNorm (fun x : UnitAddTorus (Fin d) ↦ ∑ j ∈ S', vectorTrigPoly (box' j) c' x) q volume ≤
        (C_d : ℝ≥0∞) * eLpNorm (fun x : UnitAddTorus (Fin d) ↦
          √(∑ j ∈ S', ‖vectorTrigPoly (box' j) c' x‖ ^ 2)) q volume) :
    eLpNorm (fun x₀ : UnitAddCircle ↦
        eLpNorm (fun x' : UnitAddTorus (Fin d) ↦ sliceG S box c x₀ x') q volume) q volume ≤
      (C_d : ℝ≥0∞) * eLpNorm (fun x : UnitAddTorus (Fin (d + 1)) ↦
        √(∑ j ∈ S, ‖vectorTrigPoly (box j) c x‖ ^ 2)) q volume := by
  let T' : Finset (Fin d → ℤ) := S.image Fin.tail
  let e₀ : S.image (· 0) ≃ Fin (S.image (· 0)).card := (S.image (· 0)).equivFin
  let W : UnitAddTorus (Fin (d + 1)) → ℝ := fun x ↦ √(∑ j ∈ S, ‖vectorTrigPoly (box j) c x‖ ^ 2)
  have hW_cont : Continuous W := continuous_sqrt_sum_vectorTrigPoly S box c
  have hW_prod_cont : Continuous (fun p : UnitAddCircle × UnitAddTorus (Fin d) ↦
      W (Fin.cons p.1 p.2)) := hW_cont.comp continuous_cons_prod
  have hG_cont : Continuous (fun p : UnitAddCircle × UnitAddTorus (Fin d) ↦
      sliceG S box c p.1 p.2) := continuous_sliceG_of S box c continuous_fst continuous_snd
  have hstep2 (x₀ : UnitAddCircle) :
      eLpNorm (fun x' : UnitAddTorus (Fin d) ↦ sliceG S box c x₀ x') q volume ≤
        (C_d : ℝ≥0∞) * eLpNorm (fun x' : UnitAddTorus (Fin d) ↦ W (Fin.cons x₀ x')) q volume := by
    have hG_slice_cont : Continuous (fun x' : UnitAddTorus (Fin d) ↦ sliceG S box c x₀ x') :=
      continuous_sliceG_of S box c continuous_const continuous_id
    have hG_norm (x' : UnitAddTorus (Fin d)) :
        ‖sliceG S box c x₀ x'‖ₑ =
          ‖∑ j' ∈ T', vectorTrigPoly (dyadicBox j') (sliceCoeff S e₀ c x₀) x'‖ₑ := by
      dsimp only [sliceG]
      rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact congrArg ENNReal.ofReal (norm_sum_sliceCoeff_eq S e₀ hbox c x₀ x').symm
    have hG_eq : eLpNorm (fun x' : UnitAddTorus (Fin d) ↦ sliceG S box c x₀ x') q volume =
        eLpNorm (fun x' : UnitAddTorus (Fin d) ↦
          ∑ j' ∈ T', vectorTrigPoly (dyadicBox j') (sliceCoeff S e₀ c x₀) x') q volume := by
      rw [← eLpNorm_eNorm _ hG_slice_cont.aestronglyMeasurable,
        ← eLpNorm_eNorm _ (continuous_sum_vectorTrigPoly T' dyadicBox
          (sliceCoeff S e₀ c x₀)).aestronglyMeasurable]
      exact congrArg (fun f ↦ eLpNorm f q volume) (funext hG_norm)
    have hW_eq : (fun x' : UnitAddTorus (Fin d) ↦ W (Fin.cons x₀ x')) =
        fun x' ↦ √(∑ j' ∈ T', ‖vectorTrigPoly (dyadicBox j') (sliceCoeff S e₀ c x₀) x'‖ ^ 2) :=
      funext fun x' ↦ (sqrt_sum_norm_sq_sliceCoeff_eq S e₀ hbox c x₀ x').symm
    rw [hG_eq, hW_eq]
    exact hCd T' dyadicBox (fun _ _ ↦ mem_dyadicBox) (sliceCoeff S e₀ c x₀)
  calc eLpNorm (fun x₀ : UnitAddCircle ↦
          eLpNorm (fun x' : UnitAddTorus (Fin d) ↦ sliceG S box c x₀ x') q volume) q volume
      ≤ eLpNorm (fun x₀ : UnitAddCircle ↦ (C_d : ℝ≥0∞) *
          eLpNorm (fun x' : UnitAddTorus (Fin d) ↦ W (Fin.cons x₀ x')) q volume) q volume :=
        eLpNorm_mono_eNorm hG_cont.aestronglyMeasurable.eLpNorm_prod_right fun x₀ ↦ by
          rw [eNorm_eq_self, eNorm_eq_self]; exact hstep2 x₀
    _ = (C_d : ℝ≥0∞) * eLpNorm W q volume := by
        rw [eLpNorm_const_mul_ennreal hW_prod_cont.aestronglyMeasurable.eLpNorm_prod_right,
          ← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hW_prod_cont.aestronglyMeasurable,
          ← eLpNorm_eq_eLpNorm_cons_prod hW_cont]

end Helpers

/-- **Multidimensional sharp dyadic reverse Littlewood--Paley inequality on $\mathbb{T}^d$**:
for every dimension `d : ℕ` and $1 < q < \infty$, there exists a constant $C = C(d, q) > 0$
independent of the complex Hilbert space `H : Type u` such that for any finite family of dyadic
frequency boxes on $\mathbb{T}^d$ and any $H$-valued trigonometric polynomial coefficients, the
$L^q(\mathbb{T}^d; H)$ norm of the sum of dyadic box projections is bounded by `C` times the
$L^q(\mathbb{T}^d)$ norm of its dyadic square function. -/
theorem exists_eLpNorm_vectorTrigPoly_dyadicBox_le.{u} (d : ℕ) {q : ℝ≥0∞} (hq : 1 < q)
    (hq_top : q ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (S : Finset (Fin d → ℤ)) (box : (Fin d → ℤ) → Finset (Fin d → ℤ)),
      (∀ j k, k ∈ box j ↔ ∀ i, k i ∈ signedSegIcc (j i)) → ∀ (c : (Fin d → ℤ) → H),
      eLpNorm (fun x : UnitAddTorus (Fin d) ↦ ∑ j ∈ S, vectorTrigPoly (box j) c x) q volume ≤
        (C : ℝ≥0∞) * eLpNorm (fun x : UnitAddTorus (Fin d) ↦
          √(∑ j ∈ S, ‖vectorTrigPoly (box j) c x‖ ^ 2)) q volume := by
  induction d with
  | zero =>
      refine ⟨1, zero_lt_one, fun {H} _ _ _ S box _ c ↦ ?_⟩
      simp only [ENNReal.coe_one, one_mul]
      refine eLpNorm_mono_eNorm (continuous_sum_vectorTrigPoly S box c).aestronglyMeasurable
        fun x ↦ ?_
      rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      rcases S.eq_empty_or_nonempty with rfl | ⟨j₀, hj₀⟩
      · simp
      · have hS : S = {j₀} := Finset.eq_singleton_iff_unique_mem.2
          ⟨hj₀, fun j _ ↦ Subsingleton.elim j j₀⟩
        simp [hS, Real.sqrt_sq (norm_nonneg _)]
  | succ d ih =>
      obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_eLpNorm_le_sharpDyadicSquare_1D.{u} hq hq_top
      obtain ⟨C_d, hCd_pos, hCd⟩ := ih
      refine ⟨C₁ * C_d, mul_pos hC₁_pos hCd_pos, fun {H} _ _ _ S box hbox c ↦ ?_⟩
      have h1 := eLpNorm_succ_le_sliceG hC₁ S box hbox c
      have h2 := eLpNorm_sliceG_le_square S box hbox c (hCd (H := PiLp 2
        (fun _ : Fin (S.image (· 0)).card ↦ H)))
      exact h1.trans ((mul_le_mul_right h2 _).trans_eq (by rw [← mul_assoc, ← ENNReal.coe_mul]))

end UnitAddTorus
