module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# SIMO Interference Alignment Algebra and MIMO-to-SIMO Reduction

Algebraic and measure-theoretic machinery reducing a time-varying $K$-user $N_R \times N_T$ MIMO
interference channel to a $(K N_T)$-user $R \times 1$ SIMO interference channel
($R = \lfloor N_R / N_T \rfloor$), together with Cramer-rule polynomial alignment, monomial
containment, and witness reductions from low-dimensional systems to full-rank matrices.

All results are proved under standard Lean axioms without external assumptions.
-/

public section
noncomputable section
namespace InformationTheory

open Matrix MeasureTheory
open scoped BigOperators Matrix

/-! ### Part 1: MIMO-to-SIMO Channel Extraction, Measure Pullback, and Block Assembly -/

/-- Antenna index bound `a * (NR / NT) + r < NR` for `a < NT` and `r < NR / NT`. -/
theorem simoRxIdx_lt {NR NT : ℕ} (a : Fin NT) (r : Fin (NR / NT)) :
    a.val * (NR / NT) + r.val < NR := by
  have h1 := Nat.mul_le_mul_right (NR / NT) a.isLt
  have h2 := Nat.mul_div_le NR NT
  have h3 : a.val * (NR / NT) + r.val < (a.val + 1) * (NR / NT) := by
    rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left r.isLt _
  exact lt_of_lt_of_le h3 (le_trans h1 h2)

/-- Extract a $(K N_T)$-user $(N_R / N_T) \times 1$ SIMO channel sequence from a $K$-user
$N_R \times N_T$ MIMO channel sequence. -/
def simoSubChannel {T K NR NT : ℕ} (_hNT : 0 < NT) (_hNR : NT ≤ NR)
    (hSeq : Fin T → Fin K → Fin K → Fin NR → Fin NT → ℂ) :
    (Fin T × Fin (K * NT) × Fin (K * NT) × Fin (NR / NT)) → ℂ := fun ⟨t, s', s, r⟩ ↦
  let p' := finProdFinEquiv.symm s'; let p := finProdFinEquiv.symm s
  hSeq t p'.1 p.1 ⟨p'.2.val * (NR / NT) + r.val, simoRxIdx_lt p'.2 r⟩ p.2

/-- Evaluation of `simoSubChannel` at `(t, s', s, r)`. -/
@[simp] theorem simoSubChannel_apply {T K NR NT : ℕ} (hNT : 0 < NT) (hNR : NT ≤ NR)
    (hSeq : Fin T → Fin K → Fin K → Fin NR → Fin NT → ℂ)
    (t : Fin T) (s' s : Fin (K * NT)) (r : Fin (NR / NT)) :
    simoSubChannel hNT hNR hSeq (t, s', s, r) =
      hSeq t (finProdFinEquiv.symm s').1 (finProdFinEquiv.symm s).1
        ⟨(finProdFinEquiv.symm s').2.val * (NR / NT) + r.val,
          simoRxIdx_lt (finProdFinEquiv.symm s').2 r⟩ (finProdFinEquiv.symm s).2 := by
  unfold simoSubChannel; rfl

private theorem quasiMeasurePreserving_comp_injective {ι κ : Type*} [Fintype ι] [Fintype κ]
    (φ : ι → κ) (hφ : Function.Injective φ) :
    QuasiMeasurePreserving (fun f : κ → ℂ ↦ f ∘ φ)
      (Measure.pi fun _ : κ ↦ (volume : Measure ℂ))
      (Measure.pi fun _ : ι ↦ (volume : Measure ℂ)) := by
  classical
  let p : κ → Prop := fun k ↦ ∃ i : ι, φ i = k
  have h1 := measurePreserving_piEquivPiSubtypeProd (fun _ : κ ↦ (volume : Measure ℂ)) p
  have h2 : QuasiMeasurePreserving Prod.fst
      ((Measure.pi fun _ : Subtype p ↦ (volume : Measure ℂ)).prod
        (Measure.pi fun _ : {k : κ // ¬ p k} ↦ (volume : Measure ℂ)))
      (Measure.pi fun _ : Subtype p ↦ (volume : Measure ℂ)) := Measure.quasiMeasurePreserving_fst
  let e : ι ≃ Subtype p :=
    { toFun := fun i ↦ ⟨φ i, i, rfl⟩, invFun := fun k ↦ k.property.choose
      left_inv := fun i ↦ hφ (⟨i, rfl⟩ : ∃ j, φ j = φ i).choose_spec
      right_inv := fun ⟨_, hk⟩ ↦ Subtype.ext hk.choose_spec }
  have h3 := (measurePreserving_piCongrLeft (fun _ : Subtype p ↦ (volume : Measure ℂ)) e).symm
  convert QuasiMeasurePreserving.comp h3.quasiMeasurePreserving
    (QuasiMeasurePreserving.comp h2 h1.quasiMeasurePreserving) using 1
  ext f i
  simp [e, p, MeasurableEquiv.piCongrLeft, MeasurableEquiv.piEquivPiSubtypeProd,
    Equiv.piCongrLeft, Equiv.piEquivPiSubtypeProd]

/-- Almost-everywhere properties of the extracted SIMO channel under product Lebesgue measure
pull back to almost-everywhere properties of the ambient $5$-tensor MIMO channel. -/
theorem ae_simoSubChannel_of_ae_volume {T K NR NT : ℕ} (hNT : 0 < NT) (hNR : NT ≤ NR)
    {P : ((Fin T × Fin (K * NT) × Fin (K * NT) × Fin (NR / NT)) → ℂ) → Prop}
    (hP : ∀ᵐ h ∂MeasureTheory.volume, P h) :
    ∀ᵐ hSeq ∂(MeasureTheory.Measure.pi fun _ : Fin T ↦
      MeasureTheory.Measure.pi fun _ : Fin K ↦ MeasureTheory.Measure.pi fun _ : Fin K ↦
      MeasureTheory.Measure.pi fun _ : Fin NR ↦
      MeasureTheory.Measure.pi fun _ : Fin NT ↦ (MeasureTheory.volume : MeasureTheory.Measure ℂ)),
    P (simoSubChannel hNT hNR hSeq) := by
  let Ω₂ := (_ : Fin T) × Fin K; let Ω₃ := (_ : Ω₂) × Fin K
  let Ω₄ := (_ : Ω₃) × Fin NR; let Ω₅ := (_ : Ω₄) × Fin NT
  have hσNT : SigmaFinite (Measure.pi fun _ : Fin NT ↦ (volume : Measure ℂ)) := inferInstance
  have hσNR : SigmaFinite (Measure.pi fun _ : Fin NR ↦
      Measure.pi fun _ : Fin NT ↦ (volume : Measure ℂ)) :=
    @Measure.pi.sigmaFinite _ _ _ _ _ (fun _ ↦ hσNT)
  have hσK : SigmaFinite (Measure.pi fun _ : Fin K ↦
      Measure.pi fun _ : Fin NR ↦ Measure.pi fun _ : Fin NT ↦ (volume : Measure ℂ)) :=
    @Measure.pi.sigmaFinite _ _ _ _ _ (fun _ ↦ hσNR)
  have hm := ((@TauCeti.measurePreserving_piCurry Ω₄ (fun _ ↦ Fin NT) _ _ _ _
    (fun _ _ ↦ (volume : Measure ℂ)) (fun _ _ ↦ inferInstance)).symm.comp
    ((@TauCeti.measurePreserving_piCurry Ω₃ (fun _ ↦ Fin NR) _ _ _ _
      (fun _ _ ↦ Measure.pi fun _ : Fin NT ↦ (volume : Measure ℂ)) (fun _ _ ↦ hσNT)).symm.comp
      ((@TauCeti.measurePreserving_piCurry Ω₂ (fun _ ↦ Fin K) _ _ _ _
        (fun _ _ ↦ Measure.pi fun _ : Fin NR ↦
          Measure.pi fun _ : Fin NT ↦ (volume : Measure ℂ)) (fun _ _ ↦ hσNR)).symm.comp
        (@TauCeti.measurePreserving_piCurry (Fin T) (fun _ ↦ Fin K) _ _ _ _
          (fun _ _ ↦ Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin NR ↦
            Measure.pi fun _ : Fin NT ↦ (volume : Measure ℂ)) (fun _ _ ↦ hσK)).symm)))
  let φ : (Fin T × Fin (K * NT) × Fin (K * NT) × Fin (NR / NT)) → Ω₅ := fun ⟨t, s', s, r⟩ ↦
    let p' := finProdFinEquiv.symm s'; let p := finProdFinEquiv.symm s
    ⟨⟨⟨⟨t, p'.1⟩, p.1⟩, ⟨p'.2.val * (NR / NT) + r.val, simoRxIdx_lt p'.2 r⟩⟩, p.2⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨t₁, s'₁, s₁, r₁⟩ ⟨t₂, s'₂, s₂, r₂⟩ h
    have hpos : 0 < NR / NT := Nat.div_pos hNR hNT
    have ht : t₁ = t₂ := by simpa [φ] using congrArg (fun x : Ω₅ ↦ x.1.1.1.1) h
    have hp'1 : (finProdFinEquiv.symm s'₁).1 = (finProdFinEquiv.symm s'₂).1 := by
      simpa [φ] using congrArg (fun x : Ω₅ ↦ x.1.1.1.2) h
    have hp1 : (finProdFinEquiv.symm s₁).1 = (finProdFinEquiv.symm s₂).1 := by
      simpa [φ] using congrArg (fun x : Ω₅ ↦ x.1.1.2) h
    have hp2 : (finProdFinEquiv.symm s₁).2 = (finProdFinEquiv.symm s₂).2 := by
      simpa [φ] using congrArg (fun x : Ω₅ ↦ x.2) h
    have hnr : (finProdFinEquiv.symm s'₁).2.val * (NR / NT) + r₁.val =
        (finProdFinEquiv.symm s'₂).2.val * (NR / NT) + r₂.val := by
      simpa [φ] using congrArg (fun x : Ω₅ ↦ x.1.2.val) h
    have hp'2 : (finProdFinEquiv.symm s'₁).2.val = (finProdFinEquiv.symm s'₂).2.val := by
      have hdiv := congrArg (· / (NR / NT)) hnr
      rwa [mul_comm _ (NR / NT), Nat.mul_add_div hpos, Nat.div_eq_of_lt r₁.isLt, add_zero,
        mul_comm _ (NR / NT), Nat.mul_add_div hpos, Nat.div_eq_of_lt r₂.isLt, add_zero] at hdiv
    simp only [ht, finProdFinEquiv.symm.injective (Prod.ext hp'1 (Fin.ext hp'2)),
      finProdFinEquiv.symm.injective (Prod.ext hp1 hp2),
      Fin.ext (show r₁.val = r₂.val by rw [hp'2] at hnr; omega)]
  have hqmp : QuasiMeasurePreserving (simoSubChannel hNT hNR)
      (Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin K ↦
        Measure.pi fun _ : Fin NR ↦ Measure.pi fun _ : Fin NT ↦ (volume : Measure ℂ))
      MeasureTheory.volume := by
    convert QuasiMeasurePreserving.comp (quasiMeasurePreserving_comp_injective φ hφ_inj)
      hm.quasiMeasurePreserving using 1
    ext hSeq ⟨t, s', s, r⟩; simp only [Function.comp_apply, simoSubChannel_apply]; rfl
  exact hqmp.ae hP

/-- Time-diagonal $R T \times T$ SIMO block channel matrix from transmitter `i` to receiver `j`. -/
def simoBlockChanMat {T M R : ℕ} (h : (Fin T × Fin M × Fin M × Fin R) → ℂ) (j i : Fin M) :
    Matrix (Fin R × Fin T) (Fin T) ℂ :=
  Matrix.of fun (r, t) t' ↦ if t = t' then h (t, j, i, r) else 0

/-- Entry formula for `simoBlockChanMat`. -/
@[simp] theorem simoBlockChanMat_apply {T M R : ℕ} (h : (Fin T × Fin M × Fin M × Fin R) → ℂ)
    (j i : Fin M) (r : Fin R) (t t' : Fin T) :
    simoBlockChanMat h j i (r, t) t' = if t = t' then h (t, j, i, r) else 0 := by
  unfold simoBlockChanMat; rfl

/-- Lift a zero-forcing alignment scheme on the extracted $(K N_T)$-user $(N_R / N_T) \times 1$
SIMO channel to the original $K$-user $N_R \times N_T$ MIMO channel. -/
theorem exists_mimo_zf_of_simo_zf {T K NR NT : ℕ} (hNT : 0 < NT) (hNR : NT ≤ NR)
    (hSeq : Fin T → Fin K → Fin K → Fin NR → Fin NT → ℂ) (d : Fin (K * NT) → ℕ)
    (V_simo : ∀ s : Fin (K * NT), Matrix (Fin T) (Fin (d s)) ℂ)
    (U_simo : ∀ s : Fin (K * NT), Matrix (Fin (NR / NT) × Fin T) (Fin (d s)) ℂ)
    (hzero : ∀ j i : Fin (K * NT), i ≠ j →
      (U_simo j)ᴴ * simoBlockChanMat (simoSubChannel hNT hNR hSeq) j i * V_simo i = 0)
    (hunit : ∀ j : Fin (K * NT),
      (U_simo j)ᴴ * simoBlockChanMat (simoSubChannel hNT hNR hSeq) j j * V_simo j = 1) :
    ∃ (V : ∀ j : Fin K, Matrix (Fin (T * NT)) (Fin (∑ a : Fin NT, d (finProdFinEquiv (j, a)))) ℂ)
      (U : ∀ j : Fin K, Matrix (Fin (T * NR)) (Fin (∑ a : Fin NT, d (finProdFinEquiv (j, a)))) ℂ),
      (∀ j i : Fin K, i ≠ j → (U j)ᴴ *
        Matrix.reindex ((Equiv.sigmaEquivProd (Fin T) (Fin NR)).trans finProdFinEquiv)
          ((Equiv.sigmaEquivProd (Fin T) (Fin NT)).trans finProdFinEquiv)
          (Matrix.blockDiagonal' (fun t ↦ Matrix.of (hSeq t j i))) * V i = 0) ∧
      (∀ j : Fin K, (U j)ᴴ *
        Matrix.reindex ((Equiv.sigmaEquivProd (Fin T) (Fin NR)).trans finProdFinEquiv)
          ((Equiv.sigmaEquivProd (Fin T) (Fin NT)).trans finProdFinEquiv)
          (Matrix.blockDiagonal' (fun t ↦ Matrix.of (hSeq t j j))) * V j = 1) := by
  have hq : 0 < NR / NT := Nat.div_pos hNR hNT
  let d' : Fin K → Fin NT → ℕ := fun j a ↦ d (finProdFinEquiv (j, a))
  let V : ∀ j : Fin K, Matrix (Fin (T * NT)) (Fin (∑ a : Fin NT, d' j a)) ℂ := fun j ↦
    Matrix.of fun row col ↦
      let p := finProdFinEquiv.symm row; let q := (finSigmaFinEquiv (n := d' j)).symm col
      if p.2 = q.1 then V_simo (finProdFinEquiv (j, q.1)) p.1 q.2 else 0
  let U : ∀ j : Fin K, Matrix (Fin (T * NR)) (Fin (∑ a : Fin NT, d' j a)) ℂ := fun j ↦
    Matrix.of fun row col ↦
      let p := finProdFinEquiv.symm row; let q := (finSigmaFinEquiv (n := d' j)).symm col
      if p.2.val < NT * (NR / NT) ∧ p.2.val / (NR / NT) = q.1.val then
        U_simo (finProdFinEquiv (j, q.1)) (⟨p.2.val % (NR / NT), Nat.mod_lt _ hq⟩, p.1) q.2 else 0
  have hV_ev : ∀ i t b a (l : Fin (d' i a)),
      V i (finProdFinEquiv (t, b)) (finSigmaFinEquiv (n := d' i) ⟨a, l⟩) =
        if b = a then V_simo (finProdFinEquiv (i, a)) t l else 0 := fun i t b a l ↦ by
    dsimp only [V, Matrix.of_apply]; rw [Equiv.symm_apply_apply]
    rcases hσ : (finSigmaFinEquiv (n := d' i)).symm (finSigmaFinEquiv ⟨a, l⟩) with ⟨_, _⟩
    rw [Equiv.symm_apply_apply] at hσ; cases hσ; rfl
  have hU_ev : ∀ j t nr a' (l' : Fin (d' j a')),
      U j (finProdFinEquiv (t, nr)) (finSigmaFinEquiv (n := d' j) ⟨a', l'⟩) =
        if nr.val < NT * (NR / NT) ∧ nr.val / (NR / NT) = a'.val then
          U_simo (finProdFinEquiv (j, a')) (⟨nr.val % (NR / NT), Nat.mod_lt _ hq⟩, t) l' else 0 :=
    fun j t nr a' l' ↦ by
      dsimp only [U, Matrix.of_apply]; rw [Equiv.symm_apply_apply]
      rcases hσ : (finSigmaFinEquiv (n := d' j)).symm (finSigmaFinEquiv ⟨a', l'⟩) with ⟨_, _⟩
      rw [Equiv.symm_apply_apply] at hσ; cases hσ; rfl
  have hentry : ∀ j i a' (l' : Fin (d' j a')) a (l : Fin (d' i a)),
      ((U j)ᴴ * Matrix.reindex ((Equiv.sigmaEquivProd (Fin T) (Fin NR)).trans finProdFinEquiv)
        ((Equiv.sigmaEquivProd (Fin T) (Fin NT)).trans finProdFinEquiv)
        (Matrix.blockDiagonal' (fun t ↦ Matrix.of (hSeq t j i))) * V i)
        (finSigmaFinEquiv (n := d' j) ⟨a', l'⟩) (finSigmaFinEquiv (n := d' i) ⟨a, l⟩) =
      ((U_simo (finProdFinEquiv (j, a')))ᴴ * simoBlockChanMat (simoSubChannel hNT hNR hSeq)
        (finProdFinEquiv (j, a')) (finProdFinEquiv (i, a)) *
        V_simo (finProdFinEquiv (i, a))) l' l := by
    intro j i a' l' a l
    let eR := (Equiv.sigmaEquivProd (Fin T) (Fin NR)).trans finProdFinEquiv
    let eT := (Equiv.sigmaEquivProd (Fin T) (Fin NT)).trans finProdFinEquiv
    let Hji := Matrix.reindex eR eT (Matrix.blockDiagonal' (fun t ↦ Matrix.of (hSeq t j i)))
    have hHV : ∀ t nr, (Hji * V i) (finProdFinEquiv (t, nr)) (finSigmaFinEquiv (n := d' i) ⟨a, l⟩)
        = hSeq t j i nr a * V_simo (finProdFinEquiv (i, a)) t l := fun t nr ↦ by
      rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
        Finset.sum_eq_single t]
      · rw [Finset.sum_eq_single a]
        · rw [hV_ev]; simp [Hji, eR, eT]
        · intro b _ hba; rw [hV_ev]; simp [hba]
        · exact fun ha ↦ absurd (Finset.mem_univ a) ha
      · exact fun t' _ ht' ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [Hji, eR, eT, Matrix.blockDiagonal'_apply, Ne.symm ht']
      · exact fun ht ↦ absurd (Finset.mem_univ t) ht
    rw [Matrix.mul_assoc, Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
      Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    let f : Fin (NR / NT) → Fin NR := fun r ↦ ⟨a'.val * (NR / NT) + r.val, simoRxIdx_lt a' r⟩
    have hf_inj : Function.Injective f := fun _ _ hr ↦
      Fin.ext (by have := congrArg Fin.val hr; dsimp only [f] at this; omega)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.image f Finset.univ))]
    · rw [Finset.sum_image (fun _ _ _ _ hxy ↦ hf_inj hxy)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hHV t (f r), Matrix.conjTranspose_apply, hU_ev, Matrix.mul_apply, Finset.sum_eq_single t]
      · have hlt : (f r).val < NT * (NR / NT) := lt_of_lt_of_le (by
          change a'.val * (NR / NT) + r.val < (a'.val + 1) * (NR / NT)
          rw [Nat.add_mul,
            one_mul]; exact Nat.add_lt_add_left r.isLt _) (Nat.mul_le_mul_right _ a'.isLt)
        have hdiv : (f r).val / (NR / NT) = a'.val := by
          change (a'.val * (NR / NT) + r.val) / (NR / NT) = a'.val
          rw [mul_comm a'.val, Nat.mul_add_div hq, Nat.div_eq_of_lt r.isLt, add_zero]
        have hmod : (⟨(f r).val % (NR / NT), Nat.mod_lt _ hq⟩ : Fin (NR / NT)) = r := Fin.ext (by
          change (a'.val * (NR / NT) + r.val) % (NR / NT) = r.val
          rw [mul_comm a'.val, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt])
        simp only [hlt, hdiv, and_self, ↓reduceIte, hmod, Matrix.conjTranspose_apply,
          simoBlockChanMat_apply, simoSubChannel_apply, Equiv.symm_apply_apply]; rfl
      · intro t' _ ht'; simp [simoBlockChanMat_apply, Ne.symm ht']
      · exact fun ht ↦ absurd (Finset.mem_univ t) ht
    · intro nr _ hnr
      have hnot : ¬ (nr.val < NT * (NR / NT) ∧ nr.val / (NR / NT) = a'.val) := fun ⟨_, hdiv⟩ ↦
        hnr (Finset.mem_image.mpr ⟨⟨nr.val % (NR / NT), Nat.mod_lt _ hq⟩, Finset.mem_univ _,
          Fin.ext (by change a'.val * (NR / NT) + nr.val % (NR / NT) = nr.val
                      rw [← hdiv, mul_comm]; exact Nat.div_add_mod nr.val (NR / NT))⟩)
      rw [Matrix.conjTranspose_apply, hU_ev]; simp [hnot]
  refine ⟨V, U, ?_, ?_⟩
  · intro j i hij; ext col' col
    obtain ⟨⟨a', l'⟩, rfl⟩ := (finSigmaFinEquiv (n := d' j)).surjective col'
    obtain ⟨⟨a, l⟩, rfl⟩ := (finSigmaFinEquiv (n := d' i)).surjective col
    rw [hentry, hzero _ _ (fun h ↦ hij (congrArg Prod.fst (finProdFinEquiv.injective h)))]; rfl
  · intro j; ext col' col
    obtain ⟨⟨a', l'⟩, rfl⟩ := (finSigmaFinEquiv (n := d' j)).surjective col'
    obtain ⟨⟨a, l⟩, rfl⟩ := (finSigmaFinEquiv (n := d' j)).surjective col
    rw [hentry]; by_cases ha : a = a'
    · subst ha; rw [hunit (finProdFinEquiv (j, a))]; simp [Matrix.one_apply]
    · rw [hzero _ _ (fun h ↦ ha (congrArg Prod.snd (finProdFinEquiv.injective h)))]
      simp [Ne.symm ha]

/-! ### Part 2: SIMO Reference Sets, Cramer's Rule, and Monomial Alignment Containment -/

/-- Reference interferer indexing for receiver `j : Fin M` with $0 < R$ and $R + 1 \le M$. -/
def iaRefIdx (M R : ℕ) (_hR : 0 < R) (hM : R + 1 ≤ M) (j : Fin M) (r : Fin R) : Fin M :=
  if j.val < R + 1 then if r.val < j.val then ⟨r.val, by omega⟩ else ⟨r.val + 1, by omega⟩
  else ⟨r.val, by omega⟩

/-- Definitional equation for `iaRefIdx`. -/
theorem iaRefIdx_def (M R : ℕ) (hR : 0 < R) (hM : R + 1 ≤ M) (j : Fin M) (r : Fin R) :
    iaRefIdx M R hR hM j r = if j.val < R + 1 then
      if r.val < j.val then ⟨r.val, by omega⟩ else ⟨r.val +
        1, by omega⟩ else ⟨r.val, by omega⟩ := by
  unfold iaRefIdx; rfl

/-- No reference interferer of receiver `j` equals `j`. -/
theorem iaRefIdx_ne_self (M R : ℕ) (hR : 0 < R) (hM : R + 1 ≤ M) (j : Fin M) (r : Fin R) :
    iaRefIdx M R hR hM j r ≠ j := fun h ↦ by
  have hv := congrArg Fin.val h; rw [iaRefIdx_def] at hv
  split_ifs at hv <;> dsimp only at hv <;> omega

/-- The reference interferer map `iaRefIdx M R hR hM j` is injective. -/
theorem iaRefIdx_injective (M R : ℕ) (hR : 0 < R) (hM : R + 1 ≤ M) (j : Fin M) :
    Function.Injective (iaRefIdx M R hR hM j) := fun _ _ h ↦ by
  have hv := congrArg Fin.val h; rw [iaRefIdx_def, iaRefIdx_def] at hv
  apply Fin.ext; split_ifs at hv <;> dsimp only at hv <;> omega

/-- Every reference interferer index is strictly less than `R + 1`. -/
theorem iaRefIdx_lt_succ (M R : ℕ) (hR : 0 < R) (hM : R + 1 ≤ M) (j : Fin M) (r : Fin R) :
    (iaRefIdx M R hR hM j r).val < R + 1 := by
  rw [iaRefIdx_def]; split_ifs <;> dsimp only <;> omega

/-- Non-reference interfering transmitters for receiver `j`. -/
abbrev IANonRef (M R : ℕ) (hR : 0 < R) (hM : R + 1 ≤ M) (j : Fin M) : Type :=
  {i : Fin M // i ≠ j ∧ ∀ r : Fin R, iaRefIdx M R hR hM j r ≠ i}

/-- Index type for the $M R (M - R - 1)$ Cramer-rule alignment variables. -/
abbrev IAVarIdx (M R : ℕ) (hR : 0 < R) (hM : R + 1 ≤ M) : Type :=
  (j : Fin M) × IANonRef M R hR hM j × Fin R

/-- The number of Cramer-rule alignment variables is $M R (M - R - 1)$. -/
theorem card_iaVarIdx (M R : ℕ) (hR : 0 < R) (hM : R + 1 ≤ M) :
    Fintype.card (IAVarIdx M R hR hM) = M * R * (M - R - 1) := by
  have hnonref : ∀ j : Fin M, Fintype.card (IANonRef M R hR hM j) = M - R - 1 := fun j ↦ by
    rw [Fintype.card_subtype]
    let S : Finset (Fin M) := insert j (Finset.image (iaRefIdx M R hR hM j) Finset.univ)
    have hnotmem : j ∉ Finset.image (iaRefIdx M R hR hM j) Finset.univ := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun r ↦ iaRefIdx_ne_self M R hR hM j r
    have hcardS : S.card = R + 1 := by
      rw [Finset.card_insert_of_notMem hnotmem,
        Finset.card_image_of_injective _ (iaRefIdx_injective M R hR hM j),
        Finset.card_univ, Fintype.card_fin]
    have hfilt : Finset.filter (fun i : Fin M ↦ i ≠ j ∧ ∀ r : Fin R, iaRefIdx M R hR hM j r ≠ i)
        Finset.univ = Finset.univ \ S := by
      ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_image, not_or, not_exists]
    rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcardS]
    omega
  simp only [IAVarIdx, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, hnonref,
    Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring

/-- Channel coefficient coordinate index for a `T`-symbol, `M`-user, `R`-antenna SIMO system. -/
abbrev SIMOChanIdx (T M R : ℕ) : Type := Fin T × Fin M × Fin M × Fin R

/-- Auxiliary weight coordinate index `(b, t)` for `R` base vectors across `T` time slots. -/
abbrev SIMOWIdx (R T : ℕ) : Type := Fin R × Fin T

/-- The $R \times R$ reference channel matrix polynomial at receiver `j'` and time `t`. -/
def iaRefMatrixPoly (T M R : ℕ) (hR : 0 < R) (hM : R + 1 ≤ M) (j' : Fin M) (t : Fin T) :
    Matrix (Fin R) (Fin R) (MvPolynomial (SIMOChanIdx T M R ⊕ SIMOWIdx R T) ℂ) :=
  Matrix.of fun r' r ↦ MvPolynomial.X (Sum.inl (t, j', iaRefIdx M R hR hM j' r, r'))

/-- Entry formula for `iaRefMatrixPoly`. -/
@[simp] theorem iaRefMatrixPoly_apply (T M R : ℕ) (hR : 0 < R) (hM : R + 1 ≤ M)
    (j' : Fin M) (t : Fin T) (r' r : Fin R) : iaRefMatrixPoly T M R hR hM j' t r' r =
      MvPolynomial.X (Sum.inl (t, j', iaRefIdx M R hR hM j' r, r')) := by
  unfold iaRefMatrixPoly; rfl

/-- Determinant polynomial of the $R \times R$ reference channel matrix at `(j', t)`. -/
def iaRefDetPoly (T M R : ℕ) (hR : 0 < R) (hM : R + 1 ≤ M) (j' : Fin M) (t : Fin T) :
    MvPolynomial (SIMOChanIdx T M R ⊕ SIMOWIdx R T) ℂ := (iaRefMatrixPoly T M R hR hM j' t).det

/-- Definitional equation for `iaRefDetPoly`. -/
theorem iaRefDetPoly_def (T M R : ℕ) (hR : 0 < R) (hM : R + 1 ≤ M) (j' : Fin M) (t : Fin T) :
    iaRefDetPoly T M R hR hM j' t = (iaRefMatrixPoly T M R hR hM j' t).det := by
  unfold iaRefDetPoly; rfl

/-- Product of all reference channel determinant polynomials over all receivers and times. -/
def iaAllRefDetPoly (T M R : ℕ) (hR : 0 < R) (hM : R + 1 ≤ M) :
    MvPolynomial (SIMOChanIdx T M R ⊕ SIMOWIdx R T) ℂ :=
  ∏ j' : Fin M, ∏ t : Fin T, iaRefDetPoly T M R hR hM j' t

/-- Definitional equation for `iaAllRefDetPoly`. -/
theorem iaAllRefDetPoly_def (T M R : ℕ) (hR : 0 < R) (hM : R + 1 ≤ M) :
    iaAllRefDetPoly T M R hR hM = ∏ j' : Fin M, ∏ t : Fin T, iaRefDetPoly T M R hR hM j' t := by
  unfold iaAllRefDetPoly; rfl

/-- Cramer-rule numerator polynomial for alignment variable `e = ⟨j', i', r⟩` at time `t`. -/
def iaCramerNumPoly (T M R : ℕ) (hR : 0 < R) (hM : R + 1 ≤ M)
    (e : IAVarIdx M R hR hM) (t : Fin T) : MvPolynomial (SIMOChanIdx T M R ⊕ SIMOWIdx R T) ℂ :=
  ((iaRefMatrixPoly T M R hR hM e.1 t).adjugate.mulVec
    fun r' ↦ MvPolynomial.X (Sum.inl (t, e.1, e.2.1.val, r'))) e.2.2

/-- Definitional equation for `iaCramerNumPoly`. -/
theorem iaCramerNumPoly_def (T M R : ℕ) (hR : 0 < R) (hM : R + 1 ≤ M)
    (e : IAVarIdx M R hR hM) (t : Fin T) :
    iaCramerNumPoly T M R hR hM e t = ((iaRefMatrixPoly T M R hR hM e.1 t).adjugate.mulVec
      fun r' ↦ MvPolynomial.X (Sum.inl (t, e.1, e.2.1.val, r'))) e.2.2 := by
  unfold iaCramerNumPoly; rfl

/-- Exact polynomial Cramer-rule identity for a non-reference channel entry. -/
theorem iaRefDetPoly_mul_X_eq (T M R : ℕ) (hR : 0 < R) (hM : R + 1 ≤ M)
    (j' : Fin M) (i' : IANonRef M R hR hM j') (t : Fin T) (r' : Fin R) :
    iaRefDetPoly T M R hR hM j' t * MvPolynomial.X (Sum.inl (t, j', i'.val, r')) =
      ∑ r : Fin R, MvPolynomial.X (Sum.inl (t, j', iaRefIdx M R hR hM j' r, r')) *
        iaCramerNumPoly T M R hR hM ⟨j', i', r⟩ t := by
  let A := iaRefMatrixPoly T M R hR hM j' t
  let v : Fin R → MvPolynomial (SIMOChanIdx T M R ⊕ SIMOWIdx R T) ℂ :=
    fun r'' ↦ MvPolynomial.X (Sum.inl (t, j', i'.val, r''))
  have hvec := congrFun (congrArg (fun M' ↦ M'.mulVec v) (Matrix.mul_adjugate A)) r'
  rw [← Matrix.mulVec_mulVec] at hvec
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at hvec
  rw [iaRefDetPoly_def, ← hvec, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; dsimp only [A, v]
  rw [iaRefMatrixPoly_apply, iaCramerNumPoly_def]

/-- Cleared-denominator monomial polynomial of degree at most `n` in each Cramer variable. -/
def iaClearedMonomPoly (T M R : ℕ) (hR : 0 < R) (hM : R + 1 ≤ M) (n : ℕ) (t : Fin T)
    (k : IAVarIdx M R hR hM → Fin (n + 1)) : MvPolynomial (SIMOChanIdx T M R ⊕ SIMOWIdx R T) ℂ :=
  ∏ e : IAVarIdx M R hR hM, (iaCramerNumPoly T M R hR hM e t) ^ (k e).val *
    (iaRefDetPoly T M R hR hM e.1 t) ^ (n - (k e).val)

/-- Definitional equation for `iaClearedMonomPoly`. -/
theorem iaClearedMonomPoly_def (T M R : ℕ) (hR : 0 < R) (hM : R + 1 ≤ M) (n : ℕ) (t : Fin T)
    (k : IAVarIdx M R hR hM → Fin (n + 1)) :
    iaClearedMonomPoly T M R hR hM n t k =
      ∏ e : IAVarIdx M R hR hM, (iaCramerNumPoly T M R hR hM e t) ^ (k e).val *
        (iaRefDetPoly T M R hR hM e.1 t) ^ (n - (k e).val) := by unfold iaClearedMonomPoly; rfl

/-- Common cleared denominator polynomial at time slot `t` for exponent bound `n`. -/
def iaDenomPoly (T M R : ℕ) (hR : 0 < R) (hM : R + 1 ≤ M) (n : ℕ) (t : Fin T) :
    MvPolynomial (SIMOChanIdx T M R ⊕ SIMOWIdx R T) ℂ :=
  ∏ e : IAVarIdx M R hR hM, (iaRefDetPoly T M R hR hM e.1 t) ^ n

/-- Definitional equation for `iaDenomPoly`. -/
theorem iaDenomPoly_def (T M R : ℕ) (hR : 0 < R) (hM : R + 1 ≤ M) (n : ℕ) (t : Fin T) :
    iaDenomPoly T M R hR hM n t =
      ∏ e : IAVarIdx M R hR hM, (iaRefDetPoly T M R hR hM e.1 t) ^ n := by unfold iaDenomPoly; rfl

private theorem iaCramerNumPoly_mul_iaClearedMonomPoly (T M R : ℕ) (hR : 0 < R) (hM : R + 1 ≤ M)
    (n : ℕ) (t : Fin T) (k : IAVarIdx M R hR hM → Fin (n + 1))
    (e₀ : IAVarIdx M R hR hM) (hlt : (k e₀).val < n) :
    iaCramerNumPoly T M R hR hM e₀ t * iaClearedMonomPoly T M R hR hM n t k =
      iaRefDetPoly T M R hR hM e₀.1 t * iaClearedMonomPoly T M R hR hM n t
        (Function.update k e₀ ⟨(k e₀).val + 1, by omega⟩) := by
  simp only [iaClearedMonomPoly_def]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀)]
  have herase :
      ∏ e ∈ Finset.univ.erase e₀, iaCramerNumPoly T M R hR hM e t ^ (k e).val *
          iaRefDetPoly T M R hR hM e.1 t ^ (n - (k e).val) =
      ∏ e ∈ Finset.univ.erase e₀,
        iaCramerNumPoly T M R hR hM e t ^ (Function.update k e₀ ⟨(k e₀).val + 1, by omega⟩ e).val *
        iaRefDetPoly T M R hR hM e.1 t ^
          (n - (Function.update k e₀ ⟨(k e₀).val + 1, by omega⟩ e).val) :=
    Finset.prod_congr rfl fun e he ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
  rw [← herase, Function.update_self, show n - (k e₀).val =
    (n - ((k e₀).val + 1)) + 1 by omega]; ring

/-- Stream column index type for transmitter `s : Fin M` with alignment parameter `n`. -/
abbrev IAStreamCol (M R : ℕ) (hR : 0 < R) (hM : R + 1 ≤ M) (n : ℕ) (s : Fin M) : Type :=
  Fin R × (IAVarIdx M R hR hM → Fin (if s.val < R + 1 then n + 1 else n))

/-- Cardinality of `IAStreamCol`. -/
theorem card_iaStreamCol (M R : ℕ) (hR : 0 < R) (hM : R + 1 ≤ M) (n : ℕ) (s : Fin M) :
    Fintype.card (IAStreamCol M R hR hM n s) =
      R * (if s.val < R + 1 then n + 1 else n) ^ (M * R * (M - R - 1)) := by
  simp only [IAStreamCol, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin,
    Finset.prod_const, Finset.card_univ, card_iaVarIdx]

/-- Polynomial SIMO precoder matrix for transmitter `s : Fin M`. -/
def iaSIMOPrecoder (T M R : ℕ) (hR : 0 < R) (hM : R + 1 ≤ M) (n : ℕ)
    (h : SIMOChanIdx T M R → ℂ) (w : SIMOWIdx R T → ℂ) (s : Fin M) :
    Matrix (Fin T) (IAStreamCol M R hR hM n s) ℂ :=
  Matrix.of fun t col ↦ w (col.1, t) * MvPolynomial.eval (Sum.elim h w)
    (iaClearedMonomPoly T M R hR hM n t (fun e ↦ Fin.castLE (by split_ifs <;> omega) (col.2 e)))

/-- Entry formula for `iaSIMOPrecoder`. -/
@[simp] theorem iaSIMOPrecoder_apply (T M R : ℕ) (hR : 0 < R) (hM : R + 1 ≤ M) (n : ℕ)
    (h : SIMOChanIdx T M R → ℂ) (w : SIMOWIdx R T → ℂ) (s : Fin M)
    (t : Fin T) (col : IAStreamCol M R hR hM n s) :
    iaSIMOPrecoder T M R hR hM n h w s t col = w (col.1, t) * MvPolynomial.eval (Sum.elim h w)
      (iaClearedMonomPoly T M R hR hM n t (fun e ↦ Fin.castLE (by split_ifs <;> omega) (col.2 e)))
    := by unfold iaSIMOPrecoder; rfl

/-- The distinguished non-reference interferer `⟨R, _⟩` at any receiver `j` with `R + 1 ≤ j`. -/
def iaBoundaryNonRef (M R : ℕ) (hR : 0 < R) (hM : R + 1 ≤ M) (j : Fin M)
    (hj : R + 1 ≤ j.val) : IANonRef M R hR hM j :=
  ⟨⟨R, by omega⟩, ⟨fun heq ↦ by have hv := congrArg Fin.val heq; dsimp only at hv; omega,
    fun r heq ↦ by
      have hlt : ¬ j.val < R + 1 := by omega
      have hv := congrArg Fin.val heq; rw [iaRefIdx_def] at hv
      simp only [hlt, ↓reduceIte] at hv; omega⟩⟩

/-- Underlying index of `iaBoundaryNonRef` is `⟨R, _⟩`. -/
@[simp] theorem iaBoundaryNonRef_val (M R : ℕ) (hR : 0 < R) (hM : R + 1 ≤ M) (j : Fin M)
    (hj : R + 1 ≤ j.val) : (iaBoundaryNonRef M R hR hM j hj).val = ⟨R, by omega⟩ := by
  unfold iaBoundaryNonRef; rfl

/-- Boundary exponent tuples of transmitter `R` at receiver `j` (empty when `j < R + 1`). -/
abbrev IABoundaryCol (M R : ℕ) (hR : 0 < R) (hM : R + 1 ≤ M) (n : ℕ) (j : Fin M) : Type :=
  {k : IAVarIdx M R hR hM → Fin (n + 1) //
    if hj : R + 1 ≤ j.val then
      ∃ r : Fin R, k ⟨j, iaBoundaryNonRef M R hR hM j hj, r⟩ = Fin.last n
    else False}

/-- Interference-spanning column index type for receiver `j`. -/
abbrev IAInterfCol (M R : ℕ) (hR : 0 < R) (hM : R + 1 ≤ M) (n : ℕ) (j : Fin M) : Type :=
  (Fin R × Fin R × (IAVarIdx M R hR hM → Fin (n + 1))) ⊕ (Fin R × IABoundaryCol M R hR hM n j)

/-- Joint polynomial matrix at receiver `j` combining desired-signal (`Sum.inl`) and
interference-spanning (`Sum.inr`) columns. -/
def iaFullPolyMat (T M R : ℕ) (hR : 0 < R) (hM : R + 1 ≤ M) (n : ℕ) (j : Fin M) :
    Matrix (Fin R × Fin T) (IAStreamCol M R hR hM n j ⊕ IAInterfCol M R hR hM n j)
      (MvPolynomial (SIMOChanIdx T M R ⊕ SIMOWIdx R T) ℂ) :=
  Matrix.of fun (r, t) col ↦ match col with
    | Sum.inl (b, k) => MvPolynomial.X (Sum.inl (t, j, j, r)) * MvPolynomial.X (Sum.inr (b, t)) *
        iaClearedMonomPoly T M R hR hM n t (fun e ↦ Fin.castLE (by split_ifs <;> omega) (k e))
    | Sum.inr (Sum.inl (a, b, k)) =>
        MvPolynomial.X (Sum.inl (t, j, iaRefIdx M R hR hM j a, r)) *
          MvPolynomial.X (Sum.inr (b, t)) * iaClearedMonomPoly T M R hR hM n t k
    | Sum.inr (Sum.inr (b, k)) => MvPolynomial.X (Sum.inl (t, j, ⟨R, by omega⟩, r)) *
        MvPolynomial.X (Sum.inr (b, t)) * iaClearedMonomPoly T M R hR hM n t k.val

/-- Entry of `iaFullPolyMat` on a desired-signal column. -/
@[simp] theorem iaFullPolyMat_apply_inl (T M R : ℕ) (hR : 0 < R) (hM : R + 1 ≤
  M) (n : ℕ) (j : Fin M)
    (r : Fin R) (t : Fin T) (col : IAStreamCol M R hR hM n j) :
    iaFullPolyMat T M R hR hM n j (r, t) (Sum.inl col) =
      MvPolynomial.X (Sum.inl (t, j, j, r)) * MvPolynomial.X (Sum.inr (col.1, t)) *
        iaClearedMonomPoly T M R hR hM n t
          (fun e ↦ Fin.castLE (by split_ifs <;> omega) (col.2 e)) := by unfold iaFullPolyMat; rfl

/-- Entry of `iaFullPolyMat` on a reference-interferer column. -/
@[simp] theorem iaFullPolyMat_apply_inr_inl (T M R : ℕ) (hR : 0 < R) (hM : R + 1 ≤ M) (n : ℕ)
    (j : Fin M) (r : Fin R) (t : Fin T) (a b : Fin R) (k : IAVarIdx M R hR hM → Fin (n + 1)) :
    iaFullPolyMat T M R hR hM n j (r, t) (Sum.inr (Sum.inl (a, b, k))) =
      MvPolynomial.X (Sum.inl (t, j, iaRefIdx M R hR hM j a, r)) *
        MvPolynomial.X (Sum.inr (b, t)) * iaClearedMonomPoly T M R hR hM n t k := by
  unfold iaFullPolyMat; rfl

/-- Entry of `iaFullPolyMat` on a boundary-interferer column. -/
@[simp] theorem iaFullPolyMat_apply_inr_inr (T M R : ℕ) (hR : 0 < R) (hM : R + 1 ≤ M) (n : ℕ)
    (j : Fin M) (r : Fin R) (t : Fin T) (b : Fin R) (k : IABoundaryCol M R hR hM n j) :
    iaFullPolyMat T M R hR hM n j (r, t) (Sum.inr (Sum.inr (b, k))) =
      MvPolynomial.X (Sum.inl (t, j, ⟨R, by omega⟩, r)) *
        MvPolynomial.X (Sum.inr (b, t)) * iaClearedMonomPoly T M R hR hM n t k.val := by
  unfold iaFullPolyMat; rfl

/-- The desired-signal submatrix (`Sum.inl`) of the evaluated `iaFullPolyMat` equals
`simoBlockChanMat h j j * iaSIMOPrecoder ... h w j`. -/
theorem iaFullPolyMat_eval_submatrix_inl (T M R : ℕ) (hR : 0 < R) (hM : R + 1 ≤ M) (n : ℕ)
    (j : Fin M) (h : SIMOChanIdx T M R → ℂ) (w : SIMOWIdx R T → ℂ) :
    ((iaFullPolyMat T M R hR hM n j).map (MvPolynomial.eval (Sum.elim h w))).submatrix id Sum.inl =
      simoBlockChanMat h j j * iaSIMOPrecoder T M R hR hM n h w j := by
  ext ⟨r, t⟩ col
  rw [Matrix.submatrix_apply, Matrix.map_apply, id_eq, iaFullPolyMat_apply_inl,
    Matrix.mul_apply, Finset.sum_eq_single t]
  · simp [map_mul, MvPolynomial.eval_X, mul_assoc]
  · intro t' _ ht'; simp [simoBlockChanMat_apply, Ne.symm ht']
  · exact fun ht ↦ absurd (Finset.mem_univ t) ht

/-- Monomial alignment containment: whenever all reference channel determinants are nonzero,
every interfering channel-precoder product (`i ≠ j`) lies in the column span of the
interference submatrix (`Sum.inr`) of `iaFullPolyMat`. -/
theorem iaInterf_in_colSpan (T M R : ℕ) (hR : 0 < R) (hM : R + 1 ≤ M) (n : ℕ)
    (h : SIMOChanIdx T M R → ℂ) (w : SIMOWIdx R T → ℂ)
    (hdet : MvPolynomial.eval (Sum.elim h w) (iaAllRefDetPoly T M R hR hM) ≠ 0)
    (j i : Fin M) (hij : i ≠ j) :
    ∃ C : Matrix (IAInterfCol M R hR hM n j) (IAStreamCol M R hR hM n i) ℂ,
      simoBlockChanMat h j i * iaSIMOPrecoder T M R hR hM n h w i =
        ((iaFullPolyMat T M R hR hM n j).map (MvPolynomial.eval (Sum.elim h w))).submatrix
          id Sum.inr * C := by
  classical
  let ev := MvPolynomial.eval (Sum.elim h w)
  have hdet_jt : ∀ t : Fin T, ev (iaRefDetPoly T M R hR hM j t) ≠ 0 := fun t hzero ↦
    hdet (by
      rw [iaAllRefDetPoly_def, map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j)
        (by rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ t) hzero))
  let liftK : (IAVarIdx M R hR hM → Fin (if i.val < R + 1 then n + 1 else n)) →
      (IAVarIdx M R hR hM → Fin (n + 1)) := fun k e ↦ Fin.castLE (by split_ifs <;> omega) (k e)
  have hprod_entry : ∀ r t (col : IAStreamCol M R hR hM n i),
      (simoBlockChanMat h j i * iaSIMOPrecoder T M R hR hM n h w i) (r, t) col =
        h (t, j, i, r) * w (col.1, t) * ev (iaClearedMonomPoly T M R hR hM n t (liftK col.2)) :=
    fun r t col ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_single t]
      · simp only [simoBlockChanMat_apply, ↓reduceIte, iaSIMOPrecoder_apply, ev, liftK, mul_assoc]
      · intro t' _ ht'; simp [simoBlockChanMat_apply, Ne.symm ht']
      · exact fun ht ↦ absurd (Finset.mem_univ t) ht
  by_cases href : ∃ a : Fin R, iaRefIdx M R hR hM j a = i
  · obtain ⟨a, ha⟩ := href
    refine ⟨Matrix.of fun row col ↦ if row = Sum.inl (a, col.1, liftK col.2) then 1 else 0, ?_⟩
    ext ⟨r, t⟩ col
    rw [hprod_entry, Matrix.mul_apply, Finset.sum_eq_single (Sum.inl (a, col.1, liftK col.2))]
    · simp [ev, ha, map_mul, MvPolynomial.eval_X, mul_assoc]
    · intro row _ hne; simp [hne]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  · push Not at href
    let iNR : IANonRef M R hR hM j := ⟨i, hij, href⟩
    let mkBd (col : IAStreamCol M R hR hM n i) (hiR : i.val = R ∧ R + 1 ≤ j.val)
        (hbd : ∃ r₀ : Fin R, liftK col.2 ⟨j, iNR, r₀⟩ = Fin.last n) : IABoundaryCol M R hR hM n j :=
      ⟨liftK col.2, by
        simp only [hiR.2, ↓reduceDIte]; obtain ⟨r₀, hr₀⟩ := hbd
        have heq : iNR = iaBoundaryNonRef M R hR hM j hiR.2 := Subtype.ext (Fin.ext hiR.1)
        exact ⟨r₀, by simpa [heq] using hr₀⟩⟩
    let C : Matrix (IAInterfCol M R hR hM n j) (IAStreamCol M R hR hM n i) ℂ :=
      Matrix.of fun row col ↦
        if hbd : ∃ r₀ : Fin R, liftK col.2 ⟨j, iNR, r₀⟩ = Fin.last n then
          if hiR : i.val = R ∧ R + 1 ≤ j.val then
            if row = Sum.inr (col.1, mkBd col hiR hbd) then 1 else 0 else 0
        else match row with
          | Sum.inl (a, b, k) =>
              if b = col.1 ∧ k = Function.update (liftK col.2) ⟨j, iNR, a⟩
                ⟨(liftK col.2 ⟨j, iNR, a⟩).val + 1, by
                  have hne : (liftK col.2 ⟨j, iNR, a⟩).val ≠ n := fun h' ↦ hbd ⟨a, Fin.ext h'⟩
                  have := (liftK col.2 ⟨j, iNR, a⟩).isLt; omega⟩ then 1 else 0
          | Sum.inr _ => 0
    refine ⟨C, ?_⟩; ext ⟨r, t⟩ col; rw [hprod_entry, Matrix.mul_apply]
    by_cases hbd : ∃ r₀ : Fin R, liftK col.2 ⟨j, iNR, r₀⟩ = Fin.last n
    · have hi_lt : i.val < R + 1 := by
        by_contra hge; obtain ⟨r₀, hr₀⟩ := hbd
        have hval := congrArg Fin.val hr₀; simp only [liftK, Fin.val_castLE, Fin.val_last] at hval
        have hlt := (col.2 ⟨j, iNR, r₀⟩).isLt; simp only [hge, ↓reduceIte] at hlt; omega
      have hj_ge : R + 1 ≤ j.val := by
        by_contra hj_lt; have hj_lt' : j.val < R + 1 := by omega
        by_cases hilt : i.val < j.val
        · exact href ⟨i.val, by omega⟩ (Fin.ext (by rw [iaRefIdx_def]; simp [hj_lt', hilt]))
        · have : i.val ≠ j.val := fun heq ↦ hij (Fin.ext heq)
          exact href ⟨i.val - 1, by omega⟩ (Fin.ext (by
            rw [iaRefIdx_def]; have hnot : ¬ (i.val - 1 < j.val) := by omega
            simp only [hj_lt', ↓reduceIte, hnot, Fin.val_mk]; omega))
      have hiR_val : i.val = R := by
        by_contra hneR; exact href ⟨i.val, by omega⟩ (Fin.ext (by
          rw [iaRefIdx_def]; have hnot : ¬ j.val < R + 1 := by omega
          simp [hnot]))
      have hiR : i.val = R ∧ R + 1 ≤ j.val := ⟨hiR_val, hj_ge⟩
      rw [Finset.sum_eq_single (Sum.inr (col.1, mkBd col hiR hbd))]
      · have hi_eq : (⟨R, by omega⟩ : Fin M) = i := Fin.ext hiR_val.symm
        simp [C, hbd, hiR, mkBd, ev, hi_eq, map_mul, MvPolynomial.eval_X, mul_assoc]
      · intro row _ hne; simp [C, hbd, hiR, hne]
      · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
    · have hlt_all : ∀ a : Fin R, (liftK col.2 ⟨j, iNR, a⟩).val < n := fun a ↦ by
        have hne : (liftK col.2 ⟨j, iNR, a⟩).val ≠ n := fun heq ↦ hbd ⟨a, Fin.ext heq⟩
        have := (liftK col.2 ⟨j, iNR, a⟩).isLt; omega
      let kNext : Fin R → (IAVarIdx M R hR hM → Fin (n + 1)) := fun a ↦
        Function.update (liftK col.2) ⟨j, iNR, a⟩
          ⟨(liftK col.2 ⟨j, iNR, a⟩).val + 1, by have := hlt_all a; omega⟩
      have hrz : ∑ x : Fin R × IABoundaryCol M R hR hM n j,
          ((iaFullPolyMat T M R hR hM n j).map ev).submatrix id Sum.inr (r, t) (Sum.inr x) *
            C (Sum.inr x) col = 0 := Finset.sum_eq_zero fun x _ ↦ by simp [C, hbd]
      rw [Fintype.sum_sum_type, hrz, add_zero, Fintype.sum_prod_type]
      apply mul_left_cancel₀ (hdet_jt t)
      have hcramer := congrArg ev (iaRefDetPoly_mul_X_eq T M R hR hM j iNR t r)
      simp only [map_mul, map_sum, MvPolynomial.eval_X, Sum.elim_inl, ev] at hcramer
      rw [show ev (iaRefDetPoly T M R hR hM j t) * (h (t, j, i, r) * w (col.1, t) *
            ev (iaClearedMonomPoly T M R hR hM n t (liftK col.2))) =
          (∑ a : Fin R, h (t, j, iaRefIdx M R hR hM j a, r) *
              ev (iaCramerNumPoly T M R hR hM ⟨j, iNR, a⟩ t)) *
            (w (col.1, t) * ev (iaClearedMonomPoly T M R hR hM n t (liftK col.2))) by
          rw [← hcramer]; ring, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single col.1]
      · rw [Finset.sum_eq_single (kNext a)]
        · have hshift := congrArg ev (iaCramerNumPoly_mul_iaClearedMonomPoly T M R hR hM n t
            (liftK col.2) ⟨j, iNR, a⟩ (hlt_all a))
          simp only [map_mul, ev] at hshift
          simp only [C, hbd, kNext, ↓reduceDIte, and_self, ↓reduceIte, Matrix.submatrix_apply,
            Matrix.map_apply, id_eq, iaFullPolyMat_apply_inr_inl, Matrix.of_apply, mul_one,
            map_mul, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr, ev]
          linear_combination h (t, j, iaRefIdx M R hR hM j a, r) * w (col.1, t) * hshift
        · intro k _ hk; simp [C, hbd, kNext, hk]
        · exact fun hk ↦ absurd (Finset.mem_univ _) hk
      · exact fun b _ hb ↦ Finset.sum_eq_zero fun k _ ↦ by simp [C, hbd, hb]
      · exact fun hb ↦ absurd (Finset.mem_univ _) hb

/-! ### Part 3: Witness Reductions to Low-Dimensional Systems -/

private theorem kronecker_mulVec_injective {m₁ n₁ m₂ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A : Matrix m₁ n₁ ℂ) (B : Matrix m₂ n₂ ℂ)
    (hA : Function.Injective A.mulVec) (hB : Function.Injective B.mulVec) :
    Function.Injective
      (Matrix.of fun (i : m₁ × m₂) (j : n₁ × n₂) ↦ A i.1 j.1 * B i.2 j.2).mulVec := by
  let K : Matrix (m₁ × m₂) (n₁ × n₂) ℂ := Matrix.of fun i j ↦ A i.1 j.1 * B i.2 j.2
  have hker : ∀ v : n₁ × n₂ → ℂ, K.mulVec v = 0 → v = 0 := fun v hv ↦ by
    have hBzero : ∀ i₂ j₁, (B.mulVec fun j₂ ↦ v (j₁, j₂)) i₂ = 0 := fun i₂ ↦
      congrFun (hA (show A.mulVec (fun j₁ ↦ (B.mulVec fun j₂ ↦ v (j₁, j₂)) i₂) = A.mulVec 0 by
        rw [Matrix.mulVec_zero]; ext i₁; have hrow := congrFun hv (i₁, i₂)
        simp only [K, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply,
          Fintype.sum_prod_type] at hrow ⊢
        rw [← hrow]; refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j₂ _ ↦ by ring))
    ext ⟨j₁, j₂⟩
    exact congrFun (hB (show B.mulVec (fun j₂' ↦ v (j₁, j₂')) = B.mulVec 0 by
      rw [Matrix.mulVec_zero]; ext i₂; exact hBzero i₂ j₁)) j₂
  exact fun x y hxy ↦ sub_eq_zero.mp (hker (x - y) (by rw [Matrix.mulVec_sub, hxy, sub_self]))

private theorem mulVec_injective_of_reindexed_submatrix {r c r' c' : Type*}
    [Fintype c] [Fintype c'] (M : Matrix r c ℂ) (K : Matrix r' c' ℂ)
    (eR : r ≃ r') (fC : c → c') (hfC : Function.Injective fC)
    (hK : Function.Injective K.mulVec) (heq : ∀ i j, M i j = K (eR i) (fC j)) :
    Function.Injective M.mulVec := by
  classical
  have hker : ∀ v : c → ℂ, M.mulVec v = 0 → v = 0 := fun v hv ↦ by
    let v' : c' → ℂ := Function.extend fC v 0
    have hv' : v' = 0 := hK (by
      rw [Matrix.mulVec_zero]; ext i'; have hrow := congrFun hv (eR.symm i')
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow ⊢
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.image fC Finset.univ))]
      · rw [Finset.sum_image (fun _ _ _ _ hxy ↦ hfC hxy), ← hrow]
        exact Finset.sum_congr rfl fun j _ ↦ by
          dsimp only [v']; rw [hfC.extend_apply, heq, Equiv.apply_symm_apply]
      · intro j' _ hj'
        have hnot : ¬ ∃ j, fC j = j' := fun ⟨j, hj⟩ ↦
          hj' (hj ▸ Finset.mem_image_of_mem fC (Finset.mem_univ j))
        simp [v', Function.extend_apply' _ _ _ hnot])
    ext j; simpa [v', hfC.extend_apply] using congrFun hv' (fC j)
  exact fun x y hxy ↦ sub_eq_zero.mp (hker (x - y) (by rw [Matrix.mulVec_sub, hxy, sub_self]))

private def iaDiagChan {T M R : ℕ} (hR : 0 < R) (hM : R + 1 ≤ M) (j : Fin M)
    (D : Fin T → Fin R → ℂ) (F : Fin T → IAVarIdx M R hR hM → ℂ) : SIMOChanIdx T M R → ℂ := by
  classical
  exact fun (t, j', i, r) ↦
    if href : ∃ a : Fin R, iaRefIdx M R hR hM j' a = i then if r = href.choose then 1 else 0
    else if hij' : i = j' then if j' = j then D t r else 0
    else F t ⟨j', ⟨i, hij', fun a ha ↦ href ⟨a, ha⟩⟩, r⟩

private lemma eval_iaDiagChan {T M R : ℕ} (hR : 0 < R) (hM : R + 1 ≤ M) (j : Fin M)
    (D : Fin T → Fin R → ℂ) (F : Fin T → IAVarIdx M R hR hM → ℂ) (w : SIMOWIdx R T → ℂ) :
    (∀ t j' a r', iaDiagChan hR hM j D F (t, j', iaRefIdx M R hR hM j' a, r') =
      if r' = a then 1 else 0) ∧
    (∀ t r, iaDiagChan hR hM j D F (t, j, j, r) = D t r) ∧
    (∀ e t, iaDiagChan hR hM j D F (t, e.1, e.2.1.val, e.2.2) = F t e) ∧
    (MvPolynomial.eval (Sum.elim (iaDiagChan hR hM j D F) w) (iaAllRefDetPoly T M R hR hM) = 1) ∧
    (∀ (n : ℕ) (t : Fin T) (k : IAVarIdx M R hR hM → Fin (n + 1)),
      MvPolynomial.eval (Sum.elim (iaDiagChan hR hM j D F) w) (iaClearedMonomPoly T M R hR hM n t k)
        = ∏ e : IAVarIdx M R hR hM, F t e ^ (k e).val) := by
  classical
  let h := iaDiagChan hR hM j D F; let ev := MvPolynomial.eval (Sum.elim h w)
  have href : ∀ t j' a r', h (t, j', iaRefIdx M R hR hM j' a, r') = if r' = a then 1 else 0 :=
    fun t j' a r' ↦ by
      have hex : ∃ a' : Fin R, iaRefIdx M R hR hM j' a' = iaRefIdx M R hR hM j' a := ⟨a, rfl⟩
      simp only [h, iaDiagChan, hex, ↓reduceDIte, iaRefIdx_injective M R hR hM j' hex.choose_spec]
  have hdir : ∀ t r, h (t, j, j, r) = D t r := fun t r ↦ by
    have hnot : ¬ ∃ a : Fin R, iaRefIdx M R hR hM j a = j :=
      fun ⟨a, ha⟩ ↦ iaRefIdx_ne_self M R hR hM j a ha
    simp [h, iaDiagChan, hnot]
  have hnr : ∀ e t, h (t, e.1, e.2.1.val, e.2.2) = F t e := by
    rintro ⟨j', ⟨i', hi'⟩, r⟩ t
    have hnot : ¬ ∃ a : Fin R, iaRefIdx M R hR hM j' a = i' := fun ⟨a, ha⟩ ↦ hi'.2 a ha
    simp only [h, iaDiagChan, hnot, ↓reduceDIte, hi'.1]
  have hmat : ∀ j' t, (iaRefMatrixPoly T M R hR hM j' t).map ev = 1 := fun j' t ↦ by
    ext r' a; simp only [Matrix.map_apply, iaRefMatrixPoly_apply, ev, MvPolynomial.eval_X,
      Sum.elim_inl, href, Matrix.one_apply]
  have hdet : ∀ j' t, ev (iaRefDetPoly T M R hR hM j' t) = 1 := fun j' t ↦ by
    rw [iaRefDetPoly_def, RingHom.map_det ev, RingHom.mapMatrix_apply, hmat j' t, Matrix.det_one]
  have hall : ev (iaAllRefDetPoly T M R hR hM) = 1 := by
    rw [iaAllRefDetPoly_def, map_prod]
    exact Finset.prod_eq_one fun j' _ ↦ by
      rw [map_prod]; exact Finset.prod_eq_one fun t _ ↦ hdet j' t
  have hcram : ∀ e t, ev (iaCramerNumPoly T M R hR hM e t) = F t e := fun e t ↦ by
    rw [iaCramerNumPoly_def, Matrix.mulVec, dotProduct, map_sum, ← hnr e t]
    have hadj : (iaRefMatrixPoly T M R hR hM e.1 t).adjugate.map ev = 1 := by
      have h1 := RingHom.map_adjugate ev (iaRefMatrixPoly T M R hR hM e.1 t)
      rwa [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hmat e.1 t, Matrix.adjugate_one] at h1
    have hterm : ∀ r', ev ((iaRefMatrixPoly T M R hR hM e.1 t).adjugate e.2.2 r') =
        if e.2.2 = r' then 1 else 0 := fun r' ↦ by
      simpa [Matrix.one_apply] using congrFun (congrFun hadj e.2.2) r'
    simp [map_mul, hterm, ev]
  refine ⟨href, hdir, hnr, hall, fun n t k ↦ ?_⟩
  change ev (iaClearedMonomPoly T M R hR hM n t k) = _
  simp only [iaClearedMonomPoly_def, map_prod, map_mul, map_pow, hcram, hdet, one_pow, mul_one]

/-- Case 1 witness reduction (`j < R + 1`): reduces full-column-rank witness existence for
`iaFullPolyMat ... j` to the $(R + 1)$-slot reduced linear system and monomial grid matrix. -/
theorem exists_case1_witness_of_reduced {T M R n : ℕ} (hR : 0 < R) (hM : R + 1 ≤ M)
    (hT : T = (R + 1) * (n + 1) ^ (M * R * (M - R - 1))) (j : Fin M) (hj : j.val < R + 1)
    (hRed : ∃ (D W : Fin R → Fin (R + 1) → ℂ),
      Function.Injective
        (Matrix.of fun (rp : Fin R × Fin (R + 1)) (col : (Fin R × Fin R) ⊕ Fin R) ↦
          match col with
          | Sum.inl (a, b) => if rp.1 = a then W b rp.2 else 0
          | Sum.inr b => D rp.1 rp.2 * W b rp.2).mulVec)
    (hGrid : Function.Injective
      (Matrix.of fun (q k : IAVarIdx M R hR hM → Fin (n + 1)) ↦
        ∏ e : IAVarIdx M R hR hM, ((q e).val : ℂ) ^ (k e).val).mulVec) :
    ∃ (h : SIMOChanIdx T M R → ℂ) (w : SIMOWIdx R T → ℂ),
      MvPolynomial.eval (Sum.elim h w) (iaAllRefDetPoly T M R hR hM) ≠ 0 ∧
      Function.Injective
        ((iaFullPolyMat T M R hR hM n j).map (MvPolynomial.eval (Sum.elim h w))).mulVec := by
  classical
  obtain ⟨D, W, hRed_inj⟩ := hRed
  let eT : Fin T ≃ Fin (R + 1) × (IAVarIdx M R hR hM → Fin (n + 1)) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, card_iaVarIdx, hT])
  let w : SIMOWIdx R T → ℂ := fun (b, t) ↦ W b (eT t).1
  obtain ⟨href_h, hdirect_h, _, hall, hmon⟩ :=
    eval_iaDiagChan hR hM j (fun t r ↦ D r (eT t).1) (fun t e ↦ (((eT t).2 e).val : ℂ)) w
  refine ⟨iaDiagChan hR hM j (fun t r ↦ D r (eT t).1) (fun t e ↦ (((eT t).2 e).val : ℂ)),
    w, by rw [hall]; exact one_ne_zero, ?_⟩
  let eR := (Equiv.prodCongrRight fun _ : Fin R ↦ eT).trans (Equiv.prodAssoc _ _ _).symm
  let liftK : (IAVarIdx M R hR hM → Fin (if j.val < R + 1 then n + 1 else n)) →
      (IAVarIdx M R hR hM → Fin (n + 1)) := fun k e ↦ Fin.castLE (by simp [hj]) (k e)
  have hbd : ∀ k : IABoundaryCol M R hR hM n j, False := fun k ↦ by
    have hk := k.property; simp only [show ¬ R + 1 ≤ j.val by omega, ↓reduceDIte] at hk
  let fC : (IAStreamCol M R hR hM n j ⊕ IAInterfCol M R hR hM n j) →
      (((Fin R × Fin R) ⊕ Fin R) × (IAVarIdx M R hR hM → Fin (n + 1)))
    | Sum.inl (b, k) => (Sum.inr b, liftK k)
    | Sum.inr (Sum.inl (a, b, k)) => (Sum.inl (a, b), k)
    | Sum.inr (Sum.inr (_, k)) => False.elim (hbd k)
  have hfC : Function.Injective fC := by
    rintro (⟨b₁, k₁⟩ | ⟨⟨a₁, b₁, k₁⟩ | ⟨_, k₁⟩⟩) (⟨b₂, k₂⟩ | ⟨⟨a₂, b₂, k₂⟩ | ⟨_, k₂⟩⟩) hcol
    all_goals try exact False.elim (hbd k₁)
    all_goals try exact False.elim (hbd k₂)
    all_goals try (simp [fC] at hcol; done)
    · simp only [fC, Prod.mk.injEq, Sum.inr.injEq] at hcol
      exact congrArg Sum.inl (Prod.ext hcol.1 (funext fun e ↦
        Fin.ext (by simpa [liftK] using congrArg Fin.val (congrFun hcol.2 e))))
    · simp only [fC, Prod.mk.injEq, Sum.inl.injEq] at hcol; simp [hcol.1.1, hcol.1.2, hcol.2]
  refine mulVec_injective_of_reindexed_submatrix _ _ eR fC hfC
    (kronecker_mulVec_injective _ _ hRed_inj hGrid) ?_
  rintro ⟨r, t⟩ (⟨b, k⟩ | ⟨⟨a, b, k⟩ | ⟨_, k⟩⟩)
  · simp only [Matrix.map_apply, iaFullPolyMat_apply_inl, map_mul, MvPolynomial.eval_X,
      Sum.elim_inl, Sum.elim_inr, hdirect_h, hmon, w, eR, fC, liftK, Matrix.of_apply,
      Equiv.trans_apply, Equiv.prodCongrRight_apply, Equiv.prodAssoc_symm_apply]
  · simp only [Matrix.map_apply, iaFullPolyMat_apply_inr_inl, map_mul, MvPolynomial.eval_X,
      Sum.elim_inl, Sum.elim_inr, href_h, hmon, w, eR, fC, Matrix.of_apply,
      Equiv.trans_apply, Equiv.prodCongrRight_apply, Equiv.prodAssoc_symm_apply]
    by_cases hr : r = a <;> simp [hr]
  · exact False.elim (hbd k)

/-- Case 2 witness reduction (`R + 1 ≤ j`): reduces full-column-rank witness existence for
`iaFullPolyMat ... j` to the $((R + 1) (n + 1)^R)$-slot reduced system and monomial grids. -/
theorem exists_case2_witness_of_reduced {T M R n : ℕ} (hR : 0 < R) (hM : R + 1 ≤ M)
    (hT : T = (R + 1) * (n + 1) ^ (M * R * (M - R - 1))) (j : Fin M) (hj : R + 1 ≤ j.val)
    (hRed : ∃ (B D W : Fin R → Fin ((R + 1) * (n + 1) ^ R) → ℂ),
      Function.Injective
        (Matrix.of fun (rt : Fin R × Fin ((R + 1) * (n + 1) ^ R))
          (col : (Fin R × Fin R × (Fin R → Fin (n + 1))) ⊕
            ((Fin R × {e : Fin R → Fin (n + 1) // ∃ i : Fin R, e i = Fin.last n}) ⊕
             (Fin R × (Fin R → Fin n)))) ↦
          match col with
          | Sum.inl (a, b, e) =>
              if rt.1 = a then W b rt.2 * ∏ i : Fin R, B i rt.2 ^ (e i).val else 0
          | Sum.inr (Sum.inl (b, e)) =>
              B rt.1 rt.2 * W b rt.2 * ∏ i : Fin R, B i rt.2 ^ (e.val i).val
          | Sum.inr (Sum.inr (b, e)) =>
              D rt.1 rt.2 * W b rt.2 * ∏ i : Fin R, B i rt.2 ^ (e i).val).mulVec)
    (hGrid : ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
      Function.Injective
        (Matrix.of fun (q k : ι → Fin (n + 1)) ↦
          ∏ e : ι, ((q e).val : ℂ) ^ (k e).val).mulVec) :
    ∃ (h : SIMOChanIdx T M R → ℂ) (w : SIMOWIdx R T → ℂ),
      MvPolynomial.eval (Sum.elim h w) (iaAllRefDetPoly T M R hR hM) ≠ 0 ∧
      Function.Injective
        ((iaFullPolyMat T M R hR hM n j).map (MvPolynomial.eval (Sum.elim h w))).mulVec := by
  classical
  obtain ⟨Bmat, Dmat, Wmat, hRed_inj⟩ := hRed
  let bNR := iaBoundaryNonRef M R hR hM j hj
  let isAct : IAVarIdx M R hR hM → Prop := fun e ↦ e.1 = j ∧ e.2.1.val = ⟨R, by omega⟩
  let PassIdx : Type := {e : IAVarIdx M R hR hM // ¬ isAct e}
  let actEmb : Fin R → IAVarIdx M R hR hM := fun r ↦ ⟨j, bNR, r⟩
  let eVar : IAVarIdx M R hR hM ≃ Fin R ⊕ PassIdx :=
    { toFun := fun e ↦ if hact : isAct e then Sum.inl e.2.2 else Sum.inr ⟨e, hact⟩
      invFun := fun | Sum.inl r => actEmb r | Sum.inr e => e.val
      left_inv := fun e ↦ by
        by_cases hact : isAct e
        · simp only [hact, ↓reduceDIte]; rcases e with ⟨j', ⟨i', hi'⟩, r⟩
          obtain ⟨rfl, hi_eq⟩ := hact
          dsimp only [actEmb]; rw [show (⟨i', hi'⟩ : IANonRef M R hR hM j') = bNR from
            Subtype.ext hi_eq]
        · simp [hact]
      right_inv := by
        rintro (r | ⟨_, he⟩)
        · exact by have hact : isAct (actEmb r) := ⟨rfl, rfl⟩; simp [actEmb, hact]
        · simp [he] }
  have hcardVar : M * R * (M - R - 1) = R + Fintype.card PassIdx := by
    rw [← card_iaVarIdx M R hR hM, Fintype.card_congr eVar, Fintype.card_sum, Fintype.card_fin]
  let eT : Fin T ≃ Fin ((R + 1) * (n + 1) ^ R) × (PassIdx → Fin (n + 1)) :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_pi, Finset.prod_const,
        Finset.card_univ, hT, hcardVar, pow_add, mul_assoc])
  let F : Fin T → IAVarIdx M R hR hM → ℂ := fun t e ↦
    if hact : isAct e then Bmat e.2.2 (eT t).1 else (((eT t).2 ⟨e, hact⟩).val : ℂ)
  let w : SIMOWIdx R T → ℂ := fun (b, t) ↦ Wmat b (eT t).1
  obtain ⟨href_h, hdirect_h, hnr_h, hall, hmon⟩ :=
    eval_iaDiagChan hR hM j (fun t r ↦ Dmat r (eT t).1) F w
  have hact_F : ∀ t r, F t (actEmb r) = Bmat r (eT t).1 := fun t r ↦ by
    have hact : isAct (actEmb r) := ⟨rfl, rfl⟩; simp [F, actEmb, hact]
  have hact_h : ∀ t r, iaDiagChan hR hM j (fun t r ↦ Dmat r (eT t).1) F (t, j, ⟨R, by omega⟩, r)
      = Bmat r (eT t).1 := fun t r ↦ by simpa [actEmb, bNR, hact_F] using hnr_h (actEmb r) t
  have hmon_split : ∀ (t : Fin T) (k : IAVarIdx M R hR hM → Fin (n + 1)),
      MvPolynomial.eval (Sum.elim (iaDiagChan hR hM j (fun t r ↦ Dmat r (eT t).1) F) w)
          (iaClearedMonomPoly T M R hR hM n t k) =
        (∏ r : Fin R, Bmat r (eT t).1 ^ (k (actEmb r)).val) *
          (∏ ep : PassIdx, (((eT t).2 ep).val : ℂ) ^ (k ep.val).val) := fun t k ↦ by
    rw [hmon, ← Equiv.prod_comp eVar.symm, Fintype.prod_sum_type]; congr 1
    · exact Finset.prod_congr rfl fun r _ ↦ by simp only [eVar, Equiv.coe_fn_symm_mk, hact_F]
    · exact Finset.prod_congr rfl fun ep _ ↦ by simp [eVar, F, ep.property]
  refine ⟨iaDiagChan hR hM j (fun t r ↦ Dmat r (eT t).1) F, w, by rw [hall]; exact one_ne_zero, ?_⟩
  let eR := (Equiv.prodCongrRight fun _ : Fin R ↦ eT).trans (Equiv.prodAssoc _ _ _).symm
  have hj_not : ¬ j.val < R + 1 := by omega
  let fC : (IAStreamCol M R hR hM n j ⊕ IAInterfCol M R hR hM n j) →
      (((Fin R × Fin R × (Fin R → Fin (n + 1))) ⊕
        ((Fin R × {e : Fin R → Fin (n + 1) // ∃ i : Fin R, e i = Fin.last n}) ⊕
         (Fin R × (Fin R → Fin n)))) × (PassIdx → Fin (n + 1)))
    | Sum.inl (b, k) => (Sum.inr (Sum.inr (b, fun r ↦ Fin.cast (by simp [hj_not]) (k (actEmb r)))),
        fun ep ↦ Fin.castLE (by simp [hj_not]) (k ep.val))
    | Sum.inr (Sum.inl (a, b, k)) => (Sum.inl (a, b, fun r ↦ k (actEmb r)), fun ep ↦ k ep.val)
    | Sum.inr (Sum.inr (b, k)) => (Sum.inr (Sum.inl (b, ⟨fun r ↦ k.val (actEmb r), by
        have hk := k.property; simp only [hj, ↓reduceDIte] at hk; exact hk⟩)),
          fun ep ↦ k.val ep.val)
  have hfC : Function.Injective fC := by
    have hext_k : ∀ {α : Type} {f g : IAVarIdx M R hR hM → α},
        (∀ r, f (actEmb r) = g (actEmb r)) → (∀ ep : PassIdx, f ep.val = g ep.val) → f = g := by
      intro α f g ha hp; ext e; have he := eVar.symm_apply_apply e
      cases hcase : eVar e with
      | inl r => rw [hcase] at he; rw [← he]; exact ha r
      | inr ep => rw [hcase] at he; rw [← he]; exact hp ep
    rintro (⟨b₁, k₁⟩ | ⟨⟨a₁, b₁, k₁⟩ | ⟨b₁, k₁⟩⟩) (⟨b₂, k₂⟩ | ⟨⟨a₂, b₂, k₂⟩ | ⟨b₂, k₂⟩⟩) hcol
    all_goals try (simp [fC] at hcol; done)
    · have h1 := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (congrArg Prod.fst hcol)))
      exact congrArg Sum.inl (Prod.ext h1.1 (hext_k
        (fun r ↦ Fin.ext (by simpa using congrArg Fin.val (congrFun h1.2 r)))
        (fun ep ↦ Fin.ext (by
          simpa [fC] using congrArg Fin.val (congrFun (congrArg Prod.snd hcol) ep)))))
    · have h1 := Prod.mk.inj (Sum.inl.inj (congrArg Prod.fst hcol))
      have h2 := Prod.mk.inj h1.2
      exact congrArg (Sum.inr ∘ Sum.inl) (Prod.ext h1.1 (Prod.ext h2.1 (hext_k
        (fun r ↦ congrFun h2.2 r) (fun ep ↦ congrFun (congrArg Prod.snd hcol) ep))))
    · have h1 := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (congrArg Prod.fst hcol)))
      exact congrArg (Sum.inr ∘ Sum.inr) (Prod.ext h1.1 (Subtype.ext (hext_k
        (fun r ↦ congrFun (congrArg Subtype.val h1.2) r)
        (fun ep ↦ congrFun (congrArg Prod.snd hcol) ep))))
  refine mulVec_injective_of_reindexed_submatrix _ _ eR fC hfC
    (kronecker_mulVec_injective _ _ hRed_inj (hGrid PassIdx)) ?_
  rintro ⟨r, t⟩ (⟨b, k⟩ | ⟨⟨a, b, k⟩ | ⟨b, k⟩⟩)
  · simp only [Matrix.map_apply, iaFullPolyMat_apply_inl, map_mul, MvPolynomial.eval_X,
      Sum.elim_inl, Sum.elim_inr, hdirect_h, hmon_split, w, eR, fC, Matrix.of_apply,
      Equiv.trans_apply, Equiv.prodCongrRight_apply, Equiv.prodAssoc_symm_apply,
      Fin.val_castLE, Fin.val_cast]; ring
  · simp only [Matrix.map_apply, iaFullPolyMat_apply_inr_inl, map_mul, MvPolynomial.eval_X,
      Sum.elim_inl, Sum.elim_inr, href_h, hmon_split, w, eR, fC, Matrix.of_apply,
      Equiv.trans_apply, Equiv.prodCongrRight_apply, Equiv.prodAssoc_symm_apply]
    by_cases hr : r = a <;> simp [hr, mul_assoc]
  · simp only [Matrix.map_apply, iaFullPolyMat_apply_inr_inr, map_mul, MvPolynomial.eval_X,
      Sum.elim_inl, Sum.elim_inr, hact_h, hmon_split, w, eR, fC, Matrix.of_apply,
      Equiv.trans_apply, Equiv.prodCongrRight_apply, Equiv.prodAssoc_symm_apply]; ring

end InformationTheory
end
end
