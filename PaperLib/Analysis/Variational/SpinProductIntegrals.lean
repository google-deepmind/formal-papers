/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Analysis.LiebThirring.AntisymmetricSpace
public import PaperLib.Analysis.LiebThirring.SpinDensityMatrix
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Many-Body Product-Measure Integral Identities

This module provides Fubini and product-measure factorization identities on the $N$-electron
spatial configuration space `CoulombEigenfunction.Config N` and the $N$-electron spin-position
configuration space `ManyBodySpinConfig N q`.

## Main results

- `PaperLib.LiebThirring.aestronglyMeasurable_spinMeasure`
- `PaperLib.LiebThirring.integrable_spinMeasure_of_forall`
- `PaperLib.LiebThirring.integrable_config_prod`
- `PaperLib.LiebThirring.integral_config_prod`
- `PaperLib.LiebThirring.integral_manyBody_prod`
- `PaperLib.LiebThirring.integral_config_twoBody_prod`
- `PaperLib.LiebThirring.integral_manyBody_twoBody_prod`

## References

- Elliott H. Lieb and Robert Seiringer, *The Stability of Matter in Quantum Mechanics*,
  Cambridge University Press, Cambridge, 2010, Chapter 3. ISBN: 978-0-521-19118-0.
  DOI: `10.1017/CBO9780511819681`.
* Heinz Siedentop, *On Csanyi's and Arias' Functional for Ground States Energy of Multi-Particle
  Fermion Systems: Asymptotics*, arXiv:2603.15301 (2026) (source licensed under CC0 1.0).
-/

public section

open MeasureTheory LiebThirring
open scoped ENNReal

namespace PaperLib.LiebThirring

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- A function on `SpinSpace (EuclideanSpace ℝ (Fin 3)) q` is `AEStronglyMeasurable` with respect
to `spinMeasure` if each spatial slice is `AEStronglyMeasurable` with respect to Lebesgue volume. -/
theorem aestronglyMeasurable_spinMeasure {q : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : SpinSpace (EuclideanSpace ℝ (Fin 3)) q → E}
    (hf : ∀ σ : Fin q, AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 3) ↦ f (x, σ)) volume) :
    AEStronglyMeasurable f (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) := by
  have hpiece (σ : Fin q) : AEStronglyMeasurable
      (fun p : SpinSpace R3 q ↦ if p.2 = σ then f (p.1, σ) else (0 : E))
      (spinMeasure R3 q) := by
    have hg : AEStronglyMeasurable (fun p : SpinSpace R3 q ↦ f (p.1, σ)) (spinMeasure R3 q) := by
      rw [spinMeasure_def]
      exact (hf σ).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hmeas_set : MeasurableSet {p : SpinSpace R3 q | p.2 = σ} :=
      (measurableSet_singleton σ).preimage measurable_snd
    exact (hg.indicator hmeas_set).congr (ae_of_all _ fun p ↦ by simp [Set.indicator])
  have hsum : ∀ S : Finset (Fin q), AEStronglyMeasurable
      (fun p : SpinSpace R3 q ↦ ∑ σ ∈ S, if p.2 = σ then f (p.1, σ) else (0 : E))
      (spinMeasure R3 q) := fun S ↦ by
    induction S using Finset.cons_induction with
    | empty => simpa using aestronglyMeasurable_const
    | cons σ S hσ ih =>
      exact ((hpiece σ).add ih).congr
        (ae_of_all _ fun p ↦ by simp only [Finset.sum_cons, Pi.add_apply])
  refine (hsum Finset.univ).congr (ae_of_all _ fun p ↦ ?_)
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- A function on `SpinSpace (EuclideanSpace ℝ (Fin 3)) q` is integrable with respect to
`spinMeasure` if each of its finitely many spatial slices is Lebesgue integrable. -/
theorem integrable_spinMeasure_of_forall {q : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : SpinSpace (EuclideanSpace ℝ (Fin 3)) q → E}
    (hf : ∀ σ : Fin q, Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ f (x, σ)) volume) :
    Integrable f (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) := by
  have hmeas : AEStronglyMeasurable f (spinMeasure R3 q) :=
    aestronglyMeasurable_spinMeasure fun σ ↦ (hf σ).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  change (∫⁻ p, ‖f p‖ₑ ∂spinMeasure R3 q) < (∞ : ℝ≥0∞)
  rw [lintegral_spinMeasure _ hmeas.eNorm]
  exact ENNReal.sum_lt_top.mpr fun σ _ ↦ (hf σ).hasFiniteIntegral

private lemma measurePreserving_ofLp_config : ∀ N : ℕ,
    MeasurePreserving (MeasurableEquiv.toLp 2 (Fin N → R3)).symm
      (volume : Measure (CoulombEigenfunction.Config N))
      (Measure.pi fun _ : Fin N ↦ (volume : Measure R3))
  | 0 => by
    refine ⟨(MeasurableEquiv.toLp 2 (Fin 0 → R3)).symm.measurable, ?_⟩
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply (MeasurableEquiv.toLp 2 _).symm.measurable hs]
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨y, hy⟩
    · simp
    · have hs_univ : s = Set.univ := Set.eq_univ_of_forall fun z ↦ Subsingleton.elim z y ▸ hy
      subst hs_univ
      rw [Set.preimage_univ]
      have h1 : (volume : Measure (CoulombEigenfunction.Config 0)) Set.univ = 1 := by
        have hb := (stdOrthonormalBasis ℝ (CoulombEigenfunction.Config 0)).addHaar_eq_volume
        rw [← hb]
        have heq :
            ((stdOrthonormalBasis ℝ (CoulombEigenfunction.Config 0)).toBasis.parallelepiped :
              Set (CoulombEigenfunction.Config 0)) = Set.univ := by
          ext x
          have hx0 : x = 0 := Subsingleton.elim x 0
          subst hx0
          simp [parallelepiped]
        rw [← heq]
        exact (stdOrthonormalBasis ℝ (CoulombEigenfunction.Config 0)).toBasis.addHaar_self
      have h2 : (Measure.pi fun _ : Fin 0 ↦ (volume : Measure R3)) Set.univ = 1 := by simp
      rw [h1, h2]
  | N + 1 => by
    let ih := measurePreserving_ofLp_config N
    let eIdx : {i : Fin (N + 1) // i ≠ 0} ≃ Fin N :=
      { toFun := fun i ↦ i.val.pred i.property
        invFun := fun j ↦ ⟨j.succ, Fin.succ_ne_zero j⟩
        left_inv := fun i ↦ by ext; simp
        right_inv := fun j ↦ by simp }
    let eRest : PiLp 2 (fun _ : {i : Fin (N + 1) // i ≠ 0} ↦ R3) ≃ₗᵢ[ℝ]
        CoulombEigenfunction.Config N :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ R3 eIdx
    let e1 : CoulombEigenfunction.Config (N + 1) ≃ₗᵢ[ℝ]
        WithLp 2 (R3 × CoulombEigenfunction.Config N) :=
      (CoulombEigenfunction.splitParticleEquiv (0 : Fin (N + 1))).trans
        (LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ R3) eRest)
    let e2 : WithLp 2 (R3 × CoulombEigenfunction.Config N) ≃ᵐ
        R3 × CoulombEigenfunction.Config N :=
      (MeasurableEquiv.toLp 2 (R3 × CoulombEigenfunction.Config N)).symm
    let e3 : R3 × CoulombEigenfunction.Config N ≃ᵐ R3 × (Fin N → R3) :=
      (MeasurableEquiv.refl R3).prodCongr (MeasurableEquiv.toLp 2 (Fin N → R3)).symm
    let e4 : R3 × (Fin N → R3) ≃ᵐ (Fin (N + 1) → R3) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ R3) 0).symm
    have hmp : MeasurePreserving (e1.toMeasurableEquiv.trans (e2.trans (e3.trans e4)))
        (volume : Measure (CoulombEigenfunction.Config (N + 1)))
        (Measure.pi fun _ : Fin (N + 1) ↦ (volume : Measure R3)) := by
      refine (e1.measurePreserving).trans ?_
      refine (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod R3
        (CoulombEigenfunction.Config N)).trans ?_
      refine ((MeasurePreserving.id volume).prod ih).trans ?_
      exact (volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ R3) 0).symm
    have hfun : ⇑(e1.toMeasurableEquiv.trans (e2.trans (e3.trans e4))) =
        ⇑(MeasurableEquiv.toLp 2 (Fin (N + 1) → R3)).symm := by
      ext x i a
      refine Fin.cases ?_ ?_ i
      · simp [e1, e2, e3, e4]; rfl
      · intro j
        simp only [e1, e2, e3, e4, eRest, MeasurableEquiv.trans_apply,
          LinearIsometryEquiv.coe_toMeasurableEquiv, MeasurableEquiv.toLp_symm_apply]
        change ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ R3 eIdx
          ((CoulombEigenfunction.splitParticleEquiv 0) x).snd).ofLp j).ofLp a =
          (x.ofLp j.succ).ofLp a
        simp [eIdx]
    rwa [hfun] at hmp

/-- The slice embedding `x ↦ (x, σ)` from `ℝ³` into `SpinSpace ℝ³ q` is quasi-measure-preserving. -/
theorem quasiMeasurePreserving_spinSection {q : ℕ} (σ : Fin q) :
    QuasiMeasurePreserving (fun x : EuclideanSpace ℝ (Fin 3) ↦ (x, σ))
      volume (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) := by
  have hm : Measurable (fun x : R3 ↦ (x, σ)) := measurable_id'.prodMk measurable_const
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
  rw [Measure.map_apply hm hs]
  rw [spinMeasure_def, Measure.prod_apply_symm hs, lintegral_count] at h0
  exact tsum_eq_zero_iff.mp h0 σ

/-- Product-of-coordinates Fubini identity on `CoulombEigenfunction.Config N`. -/
theorem integral_config_prod {N : ℕ} (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℂ) :
    ∫ x : CoulombEigenfunction.Config N, ∏ n : Fin N, f n (x n) =
      ∏ n : Fin N, ∫ y : EuclideanSpace ℝ (Fin 3), f n y := by
  have hmp := (measurePreserving_ofLp_config N).symm
  rw [← hmp.integral_comp' (f := MeasurableEquiv.toLp 2 (Fin N → R3))
    (g := fun x : CoulombEigenfunction.Config N ↦ ∏ n : Fin N, f n (x n))]
  simpa using MeasureTheory.integral_fintype_prod_eq_prod
    (μ := fun _ : Fin N ↦ (volume : Measure R3)) f

/-- Product-of-coordinates integrability on `CoulombEigenfunction.Config N`. -/
theorem integrable_config_prod {N : ℕ} {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf : ∀ n, Integrable (f n) volume) :
    Integrable (fun x : CoulombEigenfunction.Config N ↦ ∏ n : Fin N, f n (x n)) volume := by
  have hmp := measurePreserving_ofLp_config N
  have hpi : Integrable (fun x : Fin N → R3 ↦ ∏ n : Fin N, f n (x n))
      (Measure.pi fun _ : Fin N ↦ (volume : Measure R3)) :=
    MeasureTheory.Integrable.fintype_prod hf
  exact (hmp.integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin N → R3)).symm.measurableEmbedding).mpr hpi

/-- Product-of-coordinates Fubini identity on `ManyBodySpinConfig N q`. -/
theorem integral_manyBody_prod {N q : ℕ}
    {F : Fin N → SpinSpace (EuclideanSpace ℝ (Fin 3)) q → ℂ}
    (hF : ∀ n σ, Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ F n (y, σ)) volume) :
    ∫ p : ManyBodySpinConfig N q, ∏ n : Fin N, F n (p.1 n, p.2 n) ∂manyBodyMeasure N q =
      ∏ n : Fin N, ∫ z : SpinSpace (EuclideanSpace ℝ (Fin 3)) q,
        F n z ∂spinMeasure (EuclideanSpace ℝ (Fin 3)) q := by
  have hint : Integrable (fun p : ManyBodySpinConfig N q ↦ ∏ n : Fin N, F n (p.1 n, p.2 n))
      (manyBodyMeasure N q) :=
    integrable_manyBodyMeasure_of_forall fun s ↦ integrable_config_prod fun n ↦ hF n (s n)
  rw [integral_manyBodyMeasure hint]
  have hstep : ∀ s : Fin N → Fin q,
      (∫ x : CoulombEigenfunction.Config N, ∏ n : Fin N, F n (x n, s n)) =
        ∏ n : Fin N, ∫ y : R3, F n (y, s n) := fun s ↦
    integral_config_prod (fun n y ↦ F n (y, s n))
  simp_rw [hstep]
  rw [← Fintype.prod_sum (fun n σ ↦ ∫ y : R3, F n (y, σ))]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  rw [integral_spinMeasure (F n) (integrable_spinMeasure_of_forall (hF n))]

private def splitTwoSubEquiv {N : ℕ} {m n : Fin N} (hmn : m ≠ n) :
    {r : {r : Fin N // r ≠ m} // r ≠ ⟨n, hmn.symm⟩} ≃ {r : Fin N // r ≠ m ∧ r ≠ n} where
  toFun r := ⟨r.val.val, r.val.property, fun h ↦ r.property (Subtype.ext h)⟩
  invFun r := ⟨⟨r.val, r.property.1⟩, fun h ↦ r.property.2 (congrArg Subtype.val h)⟩
  left_inv r := by ext; rfl
  right_inv r := by ext; rfl

private def splitTwoEquiv {N : ℕ} {α : Type*} {m n : Fin N} (hmn : m ≠ n) :
    (Fin N → α) ≃ (α × α) × ({r : Fin N // r ≠ m ∧ r ≠ n} → α) :=
  (Equiv.piEquivPiSubtypeProd (· = m) (fun _ : Fin N ↦ α)).trans <|
  ((Equiv.piUnique (fun _ : {r : Fin N // r = m} ↦ α)).prodCongr
    ((Equiv.piEquivPiSubtypeProd (· = ⟨n, hmn.symm⟩) (fun _ : {r : Fin N // r ≠ m} ↦ α)).trans
      ((Equiv.piUnique (fun _ : {r : {r : Fin N // r ≠ m} // r = ⟨n, hmn.symm⟩} ↦ α)).prodCongr
        (Equiv.piCongrLeft (fun _ ↦ α) (splitTwoSubEquiv hmn))))).trans
  (Equiv.prodAssoc α α ({r : Fin N // r ≠ m ∧ r ≠ n} → α)).symm

private def splitTwoMeasurableEquiv {N : ℕ} {m n : Fin N} (hmn : m ≠ n) :
    (Fin N → R3) ≃ᵐ (R3 × R3) × ({r : Fin N // r ≠ m ∧ r ≠ n} → R3) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N ↦ R3) (· = m)).trans <|
  ((MeasurableEquiv.piUnique (fun _ : {r : Fin N // r = m} ↦ R3)).prodCongr
    ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : {r : Fin N // r ≠ m} ↦ R3)
      (· = ⟨n, hmn.symm⟩)).trans
      ((MeasurableEquiv.piUnique
        (fun _ : {r : {r : Fin N // r ≠ m} // r = ⟨n, hmn.symm⟩} ↦ R3)).prodCongr
        (MeasurableEquiv.piCongrLeft (fun _ ↦ R3) (splitTwoSubEquiv hmn))))).trans
  (MeasurableEquiv.prodAssoc (α := R3) (β := R3) (γ := {r : Fin N // r ≠ m ∧ r ≠ n} → R3)).symm

private lemma measurePreserving_splitTwo {N : ℕ} {m n : Fin N} (hmn : m ≠ n) :
    MeasurePreserving (splitTwoMeasurableEquiv hmn)
      (Measure.pi fun _ : Fin N ↦ (volume : Measure R3))
      (((volume : Measure R3).prod (volume : Measure R3)).prod
        (Measure.pi fun _ : {r : Fin N // r ≠ m ∧ r ≠ n} ↦ (volume : Measure R3))) := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N ↦ R3) (· = m))
      (Measure.pi fun _ : Fin N ↦ (volume : Measure R3))
      ((@Measure.pi _ (fun _ ↦ R3) (Subtype.fintype (· = m)) _ fun _ ↦ (volume : Measure R3)).prod
        (Measure.pi fun _ : {r : Fin N // r ≠ m} ↦ (volume : Measure R3))) :=
    volume_preserving_piEquivPiSubtypeProd (fun _ : Fin N ↦ R3) (· = m)
  have h2 : MeasurePreserving
      (MeasurableEquiv.piUnique (fun _ : {r : Fin N // r = m} ↦ R3))
      (@Measure.pi _ (fun _ ↦ R3) (Subtype.fintype (· = m)) _ fun _ ↦ (volume : Measure R3))
      volume := by
    have h2' := volume_preserving_piUnique (fun _ : {r : Fin N // r = m} ↦ R3)
    have hmeq : (@Measure.pi _ (fun _ ↦ R3) (Subtype.fintype (· = m)) _
        fun _ ↦ (volume : Measure R3)) = volume := by
      change @Measure.pi _ (fun _ ↦ R3) (Subtype.fintype (· = m)) _ _ =
        @Measure.pi _ (fun _ ↦ R3) (Fintype.subtypeEq m) _ _
      congr 1; exact Subsingleton.elim _ _
    rwa [hmeq]
  have h3 : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : {r : Fin N // r ≠ m} ↦ R3)
        (· = ⟨n, hmn.symm⟩))
      (Measure.pi fun _ : {r : Fin N // r ≠ m} ↦ (volume : Measure R3))
      ((@Measure.pi _ (fun _ ↦ R3)
          (Subtype.fintype (fun r : {r : Fin N // r ≠ m} ↦ r = ⟨n, hmn.symm⟩)) _
          fun _ ↦ (volume : Measure R3)).prod
        (Measure.pi fun _ : {r : {r : Fin N // r ≠ m} // r ≠ ⟨n, hmn.symm⟩} ↦
          (volume : Measure R3))) :=
    volume_preserving_piEquivPiSubtypeProd (fun _ : {r : Fin N // r ≠ m} ↦ R3)
      (· = ⟨n, hmn.symm⟩)
  have h4 : MeasurePreserving
      (MeasurableEquiv.piUnique
        (fun _ : {r : {r : Fin N // r ≠ m} // r = ⟨n, hmn.symm⟩} ↦ R3))
      (@Measure.pi _ (fun _ ↦ R3)
        (Subtype.fintype (fun r : {r : Fin N // r ≠ m} ↦ r = ⟨n, hmn.symm⟩)) _
        fun _ ↦ (volume : Measure R3))
      volume := by
    have h4' := volume_preserving_piUnique
      (fun _ : {r : {r : Fin N // r ≠ m} // r = ⟨n, hmn.symm⟩} ↦ R3)
    have hmeq : (@Measure.pi _ (fun _ ↦ R3)
        (Subtype.fintype (fun r : {r : Fin N // r ≠ m} ↦ r = ⟨n, hmn.symm⟩)) _
        fun _ ↦ (volume : Measure R3)) = volume := by
      change @Measure.pi _ (fun _ ↦ R3)
          (Subtype.fintype (fun r : {r : Fin N // r ≠ m} ↦ r = ⟨n, hmn.symm⟩)) _ _ =
        @Measure.pi _ (fun _ ↦ R3) (Fintype.subtypeEq (⟨n, hmn.symm⟩ : {r : Fin N // r ≠ m})) _ _
      congr 1; exact Subsingleton.elim _ _
    rwa [hmeq]
  have h5 := measurePreserving_piCongrLeft (fun _ : {r : Fin N // r ≠ m ∧ r ≠ n} ↦
    (volume : Measure R3)) (splitTwoSubEquiv hmn)
  have h6 := (MeasureTheory.measurePreserving_prodAssoc (volume : Measure R3) (volume : Measure R3)
    (Measure.pi fun _ : {r : Fin N // r ≠ m ∧ r ≠ n} ↦ (volume : Measure R3))).symm
  exact h6.comp ((h2.prod ((h4.prod h5).comp h3)).comp h1)

/-- Two-body factorized Fubini identity on `CoulombEigenfunction.Config N`. -/
theorem integral_config_twoBody_prod {N : ℕ} {m n : Fin N} (hmn : m ≠ n)
    {G : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℂ}
    (hG : Integrable G ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod volume))
    {f : {r : Fin N // r ≠ m ∧ r ≠ n} → EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf : ∀ r, Integrable (f r) volume) :
    Integrable (fun x : CoulombEigenfunction.Config N ↦
        G (x m, x n) * ∏ r : {r : Fin N // r ≠ m ∧ r ≠ n}, f r (x r.val)) volume ∧
      (∫ x : CoulombEigenfunction.Config N,
          G (x m, x n) * ∏ r : {r : Fin N // r ≠ m ∧ r ≠ n}, f r (x r.val)) =
        (∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
            G p ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod volume)) *
          ∏ r : {r : Fin N // r ≠ m ∧ r ≠ n}, ∫ y : EuclideanSpace ℝ (Fin 3), f r y := by
  let e := ((MeasurableEquiv.toLp 2 (Fin N → R3)).symm).trans (splitTwoMeasurableEquiv hmn)
  have hmp := (measurePreserving_ofLp_config N).trans (measurePreserving_splitTwo hmn)
  have hprod_int := hG.mul_prod (MeasureTheory.Integrable.fintype_prod hf)
  have hcomp_eq : ∀ x : CoulombEigenfunction.Config N,
      (fun q : (R3 × R3) × ({r : Fin N // r ≠ m ∧ r ≠ n} → R3) ↦
        G q.1 * ∏ r, f r (q.2 r)) (e x) =
        G (x m, x n) * ∏ r : {r : Fin N // r ≠ m ∧ r ≠ n}, f r (x r.val) := fun _ ↦ rfl
  refine ⟨?_, ?_⟩
  · have h := (hmp.integrable_comp_emb e.measurableEmbedding).mpr hprod_int
    exact h.congr (ae_of_all _ hcomp_eq)
  · have heq := hmp.integral_comp' (f := e)
      (g := fun q : (R3 × R3) × ({r : Fin N // r ≠ m ∧ r ≠ n} → R3) ↦ G q.1 * ∏ r, f r (q.2 r))
    simp only [hcomp_eq] at heq
    rw [heq]
    rw [MeasureTheory.integral_prod_mul (f := G)
      (g := fun y : {r : Fin N // r ≠ m ∧ r ≠ n} → R3 ↦ ∏ r, f r (y r))]
    congr 1
    exact MeasureTheory.integral_fintype_prod_eq_prod
      (μ := fun _ : {r : Fin N // r ≠ m ∧ r ≠ n} ↦ (volume : Measure R3)) f

/-- Two-body factorized Fubini identity on `ManyBodySpinConfig N q`. -/
theorem integral_manyBody_twoBody_prod {N q : ℕ} {m n : Fin N} (hmn : m ≠ n)
    {G : SpinSpace (EuclideanSpace ℝ (Fin 3)) q → SpinSpace (EuclideanSpace ℝ (Fin 3)) q → ℂ}
    (hG : ∀ σ τ : Fin q,
      Integrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        G (p.1, σ) (p.2, τ)) ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod volume))
    {F : {r : Fin N // r ≠ m ∧ r ≠ n} → SpinSpace (EuclideanSpace ℝ (Fin 3)) q → ℂ}
    (hF : ∀ r σ, Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ F r (y, σ)) volume) :
    ∫ p : ManyBodySpinConfig N q,
        G (p.1 m, p.2 m) (p.1 n, p.2 n) *
          ∏ r : {r : Fin N // r ≠ m ∧ r ≠ n}, F r (p.1 r.val, p.2 r.val) ∂manyBodyMeasure N q =
      (∑ σ : Fin q, ∑ τ : Fin q,
          ∫ xy : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3), G (xy.1, σ) (xy.2, τ)
            ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod volume)) *
        ∏ r : {r : Fin N // r ≠ m ∧ r ≠ n},
          ∫ z : SpinSpace (EuclideanSpace ℝ (Fin 3)) q,
            F r z ∂spinMeasure (EuclideanSpace ℝ (Fin 3)) q := by
  have hint : Integrable (fun p : ManyBodySpinConfig N q ↦
      G (p.1 m, p.2 m) (p.1 n, p.2 n) *
        ∏ r : {r : Fin N // r ≠ m ∧ r ≠ n}, F r (p.1 r.val, p.2 r.val)) (manyBodyMeasure N q) :=
    integrable_manyBodyMeasure_of_forall fun s ↦
      (integral_config_twoBody_prod hmn (hG (s m) (s n)) (fun r ↦ hF r (s r.val))).1
  rw [integral_manyBodyMeasure hint]
  have hstep : ∀ s : Fin N → Fin q,
      (∫ x : CoulombEigenfunction.Config N,
          G (x m, s m) (x n, s n) *
            ∏ r : {r : Fin N // r ≠ m ∧ r ≠ n}, F r (x r.val, s r.val)) =
        (∫ xy : R3 × R3, G (xy.1, s m) (xy.2, s n) ∂((volume : Measure R3).prod volume)) *
          ∏ r : {r : Fin N // r ≠ m ∧ r ≠ n}, ∫ y : R3, F r (y, s r.val) := fun s ↦
    (integral_config_twoBody_prod hmn (hG (s m) (s n)) (fun r ↦ hF r (s r.val))).2
  simp_rw [hstep]
  let eSpin := splitTwoEquiv (α := Fin q) hmn
  rw [← Equiv.sum_comp eSpin.symm]
  have hev (p : (Fin q × Fin q) × ({r : Fin N // r ≠ m ∧ r ≠ n} → Fin q)) :
      (∫ xy : R3 × R3, G (xy.1, eSpin.symm p m) (xy.2, eSpin.symm p n)
          ∂((volume : Measure R3).prod volume)) *
        ∏ r : {r : Fin N // r ≠ m ∧ r ≠ n}, ∫ y : R3, F r (y, eSpin.symm p r.val) =
      (∫ xy : R3 × R3, G (xy.1, p.1.1) (xy.2, p.1.2)
          ∂((volume : Measure R3).prod volume)) *
        ∏ r : {r : Fin N // r ≠ m ∧ r ≠ n}, ∫ y : R3, F r (y, p.2 r) := by
    have hm_eq : eSpin.symm p m = p.1.1 := by simp [eSpin, splitTwoEquiv]
    have hn_eq : eSpin.symm p n = p.1.2 := by simp [eSpin, splitTwoEquiv, hmn.symm]
    have hr_eq (r : {r : Fin N // r ≠ m ∧ r ≠ n}) : eSpin.symm p r.val = p.2 r := by
      simp [eSpin, splitTwoEquiv, r.property.1, r.property.2, splitTwoSubEquiv]
    rw [hm_eq, hn_eq]
    exact congrArg _ (Finset.prod_congr rfl fun r _ ↦ by rw [hr_eq r])
  simp_rw [hev]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  congr 1
  rw [← Fintype.prod_sum (fun r σ ↦ ∫ y : R3, F r (y, σ))]
  exact Finset.prod_congr rfl fun r _ ↦
    (integral_spinMeasure (F r) (integrable_spinMeasure_of_forall (hF r))).symm

end PaperLib.LiebThirring

end
