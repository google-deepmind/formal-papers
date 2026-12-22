module

public import PaperLib.Geometry.GeometricFlowsMinMax.DeTurckNonlinear

/-!
# Small-Time Contraction Bounds for the Ricci–DeTurck Nonlinear Operator

Using the nonlinear operator `DeTurckAtlas.Nop` and `t = 0` jet identities from `DeTurckNonlinear`,
this module establishes:
1. `exists_Gext_uniform_bounds`: `T`-uniform `HolderSpace` bounds on `Gext`, `GextInv`,
   `pd1L Gext`, `G0Cut`, `G0CutInv`, `pd2L Gbase`, `Γ0Cut`, `dΓ0Cut`, `H1Cut`, and `ψSlab`
   for `0 < T ≤ A.tDet` and `‖w‖ ≤ 1`.
2. `exists_small_time_Nop_bounds`: for every `ε > 0`, there exists `T₁ ∈ (0, A.tDet]` such that
   for all `0 < T ≤ T₁`, `‖A.Nop 0‖ ≤ ε` and `A.Nop` is `ε`-Lipschitz on the closed unit ball
   of `A.TensorX hT`.
-/

public noncomputable section

open Bundle CovariantDerivative Set Filter Topology Module TauCeti ParabolicSpaceTime
open scoped NNReal ENNReal BoundedContinuousFunction ContDiff Manifold Matrix

namespace TauCeti.Manifold

section ContractionSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M]

namespace DeTurckAtlas

variable {g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  (A : DeTurckAtlas I M g₀)

omit [FiniteDimensional ℝ E] in
private theorem norm_tensorX_val {T : ℝ} {hT : 0 < T} (w : A.TensorX hT) :
    ‖w.val‖ = ‖w‖ := by
  rw [← dist_zero_right, ← dist_zero_right, Subtype.dist_eq]
  rfl

omit [FiniteDimensional ℝ E] in
private theorem norm_tensorX_nonneg {T : ℝ} {hT : 0 < T} (w : A.TensorX hT) :
    0 ≤ ‖w‖ := by
  rw [← A.norm_tensorX_val w]
  exact norm_nonneg w.val

omit [FiniteDimensional ℝ E] in
private theorem norm_tensorY_val {T : ℝ} {hT : 0 < T} (y : A.TensorY hT) :
    ‖y.val‖ = ‖y‖ := by
  rw [← dist_zero_right, ← dist_zero_right, Subtype.dist_eq]
  rfl

private theorem apply_norm_le_of_opNorm_le {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →L[ℝ] Y) {C : ℝ} (hL : ‖L‖ ≤ C) (x : X) :
    ‖L x‖ ≤ C * ‖x‖ :=
  L.le_of_opNorm_le hL x

private theorem exists_Gext_uniform_bounds :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {T : ℝ} (hT : 0 < T) (hTd : T ≤ A.tDet)
      {w : A.TensorX hT} (hw : ‖w‖ ≤ 1) (r : Fin A.N),
      (∀ a c, ‖A.GextMat hT w r a c‖ ≤ B) ∧
      (∀ p q, ‖A.GextInv hT hTd hw r p q‖ ≤ B) ∧
      (∀ m a c, ‖pd1L hT m (A.Gext hT w r a c)‖ ≤ B) ∧
      (∀ a c, ‖A.G0CutMat hT r a c‖ ≤ B) ∧
      (∀ p q, ‖A.G0CutInv hT r p q‖ ≤ B) ∧
      (∀ m a c, ‖pd1L hT m (A.G0CutC2 hT r a c)‖ ≤ B) ∧
      (∀ p q j k, ‖pd2L hT p q (A.Gbase hT r j k)‖ ≤ B) ∧
      (∀ p q l, ‖A.Γ0CutSlab hT r p q l‖ ≤ B) ∧
      (∀ m p q l, ‖A.dΓ0CutSlab hT r m p q l‖ ≤ B) ∧
      (∀ j k, ‖A.H1CutHolder r j k‖ ≤ B) ∧
      (∀ m j k, ‖A.dH1CutHolder r m j k‖ ≤ B) ∧
      (∀ p q j k, ‖A.ddH1CutHolder r p q j k‖ ≤ B) ∧
      ‖A.ψSlab hT r‖ ≤ B := by
  obtain ⟨Cval, hCval0, hCval⟩ := A.norm_valueHolderL_recX_le
  obtain ⟨Cpd1, hCpd10, hCpd1⟩ := A.norm_pd1L_recX_le
  let S1 : ℝ := ∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n, ‖A.G0CutHolder r a c‖
  let S2 : ℝ := ∑ r : Fin A.N, ∑ m : Fin A.n, ∑ a : Fin A.n, ∑ c : Fin A.n,
    ‖A.dG0CutHolder r m a c‖
  let S3 : ℝ := ∑ r : Fin A.N, ∑ p : Fin A.n, ∑ q : Fin A.n, ∑ j : Fin A.n, ∑ k : Fin A.n,
    ‖A.ddG0CutHolder r p q j k‖
  let S4 : ℝ := ∑ r : Fin A.N, ∑ j : Fin A.n, ∑ k : Fin A.n, ‖A.H1CutHolder r j k‖
  let S5 : ℝ := ∑ r : Fin A.N, ∑ m : Fin A.n, ∑ j : Fin A.n, ∑ k : Fin A.n,
    ‖A.dH1CutHolder r m j k‖
  let S6 : ℝ := ∑ r : Fin A.N, ∑ p : Fin A.n, ∑ q : Fin A.n, ∑ j : Fin A.n, ∑ k : Fin A.n,
    ‖A.ddH1CutHolder r p q j k‖
  let S7 : ℝ := ∑ r : Fin A.N, ∑ p : Fin A.n, ∑ q : Fin A.n, ∑ l : Fin A.n,
    ‖A.Γ0CutHolder r p q l‖
  let S8 : ℝ := ∑ r : Fin A.N, ∑ m : Fin A.n, ∑ p : Fin A.n, ∑ q : Fin A.n, ∑ l : Fin A.n,
    ‖A.dΓ0CutHolder r m p q l‖
  let S9 : ℝ := ∑ r : Fin A.N, ‖A.ψHolder r‖
  have hS1 : 0 ≤ S1 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hS2 : 0 ≤ S2 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hS3 : 0 ≤ S3 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hS4 : 0 ≤ S4 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hS5 : 0 ≤ S5 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hS6 : 0 ≤ S6 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hS7 : 0 ≤ S7 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hS8 : 0 ≤ S8 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hS9 : 0 ≤ S9 := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let M0 : ℝ := 1 + S1 + S2 + S3 + S4 + S5 + S6 + S7 + S8 + S9
  have hM0_ge1 : 1 ≤ M0 := by dsimp only [M0]; linarith
  let Nidx : ℝ := (A.N : ℝ) * (A.n : ℝ) * (A.n : ℝ)
  let M1 : ℝ := 49 * M0 + 24 * (Cval + Cpd1) * Nidx
  have hM1_ge1 : 1 ≤ M1 := by
    have : 0 ≤ 24 * (Cval + Cpd1) * Nidx := by positivity
    linarith
  let cMin : ℝ := min A.cDet A.cDet0
  have hcMin_pos : 0 < cMin := lt_min A.cDet_pos A.cDet0_pos
  let Binv : ℝ := (cMin⁻¹ + cMin⁻¹ ^ 2 * ((A.n.factorial : ℝ) * M1 ^ A.n)) *
    ((A.n.factorial : ℝ) * M1 ^ A.n)
  let B : ℝ := max M1 Binv
  have hB1 : 1 ≤ B := hM1_ge1.trans (le_max_left _ _)
  refine ⟨B, hB1, fun {T} hT hTd {w} hw r ↦ ?_⟩
  have hT1 : T ≤ 1 := hTd.trans A.tDet_le_one
  let lt := ParabolicC2HolderSpace.linearTime (E := EuclideanSpace ℝ (Fin A.n)) (α := dtAlpha) hT
  have hlt : ‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one lt‖ ≤ 48 := by
    have h1 := ParabolicC2HolderSpace.norm_valueHolderL_add_norm_spatialFDerivHolderL_le_mul
      dtAlpha_le_one lt
    have h2 : ‖lt‖ ≤ 2 := by dsimp only [lt]; exact norm_linearTime_le (n := A.n) hT hT1
    have hnn : 0 ≤ ‖ParabolicC2HolderSpace.spatialFDerivHolderL dtAlpha_le_one lt‖ := norm_nonneg _
    linarith
  have hle_sum3 {ι₁ ι₂ ι₃ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
      (f : ι₁ → ι₂ → ι₃ → ℝ) (hf : ∀ i j k, 0 ≤ f i j k) (i : ι₁) (j : ι₂) (k : ι₃) :
      f i j k ≤ ∑ i', ∑ j', ∑ k', f i' j' k' :=
    (Finset.single_le_sum (fun k' _ ↦ hf i j k') (Finset.mem_univ k)).trans <|
    (Finset.single_le_sum (fun j' _ ↦ Finset.sum_nonneg fun k' _ ↦ hf i j' k')
      (Finset.mem_univ j)).trans <|
    Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦
      Finset.sum_nonneg fun k' _ ↦ hf i' j' k') (Finset.mem_univ i)
  have hle_sum4 {ι₁ ι₂ ι₃ ι₄ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
      (f : ι₁ → ι₂ → ι₃ → ι₄ → ℝ) (hf : ∀ a b c d, 0 ≤ f a b c d)
      (a : ι₁) (b : ι₂) (c : ι₃) (d : ι₄) :
      f a b c d ≤ ∑ a', ∑ b', ∑ c', ∑ d', f a' b' c' d' := by
    calc f a b c d ≤ ∑ b', ∑ c', ∑ d', f a b' c' d' := hle_sum3 (f a) (hf a) b c d
      _ ≤ ∑ a', ∑ b', ∑ c', ∑ d', f a' b' c' d' :=
        Finset.single_le_sum (fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦
          Finset.sum_nonneg fun c' _ ↦ Finset.sum_nonneg fun d' _ ↦ hf a' b' c' d')
          (Finset.mem_univ a)
  have hle_sum5 {ι₁ ι₂ ι₃ ι₄ ι₅ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
      [Fintype ι₅] (f : ι₁ → ι₂ → ι₃ → ι₄ → ι₅ → ℝ) (hf : ∀ a b c d e, 0 ≤ f a b c d e)
      (a : ι₁) (b : ι₂) (c : ι₃) (d : ι₄) (e : ι₅) :
      f a b c d e ≤ ∑ a', ∑ b', ∑ c', ∑ d', ∑ e', f a' b' c' d' e' := by
    calc f a b c d e ≤ ∑ b', ∑ c', ∑ d', ∑ e', f a b' c' d' e' := hle_sum4 (f a) (hf a) b c d e
      _ ≤ ∑ a', ∑ b', ∑ c', ∑ d', ∑ e', f a' b' c' d' e' :=
        Finset.single_le_sum (fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦ Finset.sum_nonneg fun c' _ ↦
          Finset.sum_nonneg fun d' _ ↦ Finset.sum_nonneg fun e' _ ↦ hf a' b' c' d' e')
          (Finset.mem_univ a)
  have hM0_G0 (a c : Fin A.n) : ‖A.G0CutHolder r a c‖ ≤ M0 := by
    have h1 : ‖A.G0CutHolder r a c‖ ≤ S1 :=
      hle_sum3 (fun r' a' c' ↦ ‖A.G0CutHolder r' a' c'‖) (fun _ _ _ ↦ norm_nonneg _) r a c
    dsimp only [M0]; linarith
  have hM0_dG0 (m a c : Fin A.n) : ‖A.dG0CutHolder r m a c‖ ≤ M0 := by
    have h1 : ‖A.dG0CutHolder r m a c‖ ≤ S2 :=
      hle_sum4 (fun r' m' a' c' ↦ ‖A.dG0CutHolder r' m' a' c'‖) (fun _ _ _ _ ↦ norm_nonneg _)
        r m a c
    dsimp only [M0]; linarith
  have hM0_ddG0 (p q j k : Fin A.n) : ‖A.ddG0CutHolder r p q j k‖ ≤ M0 := by
    have h1 : ‖A.ddG0CutHolder r p q j k‖ ≤ S3 :=
      hle_sum5 (fun r' p' q' j' k' ↦ ‖A.ddG0CutHolder r' p' q' j' k'‖)
        (fun _ _ _ _ _ ↦ norm_nonneg _) r p q j k
    dsimp only [M0]; linarith
  have hM0_H1 (j k : Fin A.n) : ‖A.H1CutHolder r j k‖ ≤ M0 := by
    have h1 : ‖A.H1CutHolder r j k‖ ≤ S4 :=
      hle_sum3 (fun r' j' k' ↦ ‖A.H1CutHolder r' j' k'‖) (fun _ _ _ ↦ norm_nonneg _) r j k
    dsimp only [M0]; linarith
  have hM0_dH1 (m j k : Fin A.n) : ‖A.dH1CutHolder r m j k‖ ≤ M0 := by
    have h1 : ‖A.dH1CutHolder r m j k‖ ≤ S5 :=
      hle_sum4 (fun r' m' j' k' ↦ ‖A.dH1CutHolder r' m' j' k'‖) (fun _ _ _ _ ↦ norm_nonneg _)
        r m j k
    dsimp only [M0]; linarith
  have hM0_ddH1 (p q j k : Fin A.n) : ‖A.ddH1CutHolder r p q j k‖ ≤ M0 := by
    have h1 : ‖A.ddH1CutHolder r p q j k‖ ≤ S6 :=
      hle_sum5 (fun r' p' q' j' k' ↦ ‖A.ddH1CutHolder r' p' q' j' k'‖)
        (fun _ _ _ _ _ ↦ norm_nonneg _) r p q j k
    dsimp only [M0]; linarith
  have hM0_Γ0 (p q l : Fin A.n) : ‖A.Γ0CutHolder r p q l‖ ≤ M0 := by
    have h1 : ‖A.Γ0CutHolder r p q l‖ ≤ S7 :=
      hle_sum4 (fun r' p' q' l' ↦ ‖A.Γ0CutHolder r' p' q' l'‖) (fun _ _ _ _ ↦ norm_nonneg _)
        r p q l
    dsimp only [M0]; linarith
  have hM0_dΓ0 (m p q l : Fin A.n) : ‖A.dΓ0CutHolder r m p q l‖ ≤ M0 := by
    have h1 : ‖A.dΓ0CutHolder r m p q l‖ ≤ S8 :=
      hle_sum5 (fun r' m' p' q' l' ↦ ‖A.dΓ0CutHolder r' m' p' q' l'‖)
        (fun _ _ _ _ _ ↦ norm_nonneg _) r m p q l
    dsimp only [M0]; linarith
  have hM0_ψ : ‖A.ψHolder r‖ ≤ M0 := by
    have h1 : ‖A.ψHolder r‖ ≤ S9 :=
      Finset.single_le_sum (fun r' _ ↦ norm_nonneg (A.ψHolder r')) (Finset.mem_univ r)
    dsimp only [M0]; linarith
  have hw_comp (s : Fin A.N) (a c : Fin A.n) : ‖w.val s a c‖ ≤ 1 := by
    have h1 : ‖w.val s a c‖ ≤ ‖w.val‖ :=
      ((norm_le_pi_norm (w.val s a) c).trans (norm_le_pi_norm (w.val s) a)).trans
        (norm_le_pi_norm w.val s)
    rw [A.norm_tensorX_val w] at h1
    exact h1.trans hw
  have hval_rec (a c : Fin A.n) :
      ‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (A.recX hT w.val r a c)‖ ≤
        24 * Cval * Nidx := by
    have h1 := hCval hT w.val r a c
    have hsum : ∑ s : Fin A.N, ∑ a' : Fin A.n, ∑ c' : Fin A.n,
          ‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (w.val s a' c')‖ ≤ 24 * Nidx := by
      calc _ ≤ ∑ _s : Fin A.N, ∑ _a' : Fin A.n, ∑ _c' : Fin A.n, (24 : ℝ) :=
            Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a' _ ↦
              Finset.sum_le_sum fun c' _ ↦ by
                have h24 :=
                  ParabolicC2HolderSpace.norm_valueHolderL_add_norm_spatialFDerivHolderL_le_mul
                    dtAlpha_le_one (w.val s a' c')
                have hnn : 0 ≤ ‖ParabolicC2HolderSpace.spatialFDerivHolderL dtAlpha_le_one
                    (w.val s a' c')‖ := norm_nonneg _
                have hwc := hw_comp s a' c'
                linarith
        _ = 24 * Nidx := by simp [Nidx, Finset.sum_const, nsmul_eq_mul]; ring
    exact h1.trans ((mul_le_mul_of_nonneg_left hsum hCval0).trans_eq (by ring))
  have hpd1_rec (m a c : Fin A.n) :
      ‖pd1L hT m (A.recX hT w.val r a c)‖ ≤ 24 * Cpd1 * Nidx := by
    have h1 := hCpd1 hT w.val r m a c
    have hsum : ∑ s : Fin A.N, ∑ a' : Fin A.n, ∑ c' : Fin A.n,
          (‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (w.val s a' c')‖ +
            ‖ParabolicC2HolderSpace.spatialFDerivHolderL dtAlpha_le_one (w.val s a' c')‖) ≤
        24 * Nidx := by
      calc _ ≤ ∑ _s : Fin A.N, ∑ _a' : Fin A.n, ∑ _c' : Fin A.n, (24 : ℝ) :=
            Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a' _ ↦
              Finset.sum_le_sum fun c' _ ↦ by
                have h24 :=
                  ParabolicC2HolderSpace.norm_valueHolderL_add_norm_spatialFDerivHolderL_le_mul
                    dtAlpha_le_one (w.val s a' c')
                have hwc := hw_comp s a' c'
                linarith
        _ = 24 * Nidx := by simp [Nidx, Finset.sum_const, nsmul_eq_mul]; ring
    exact h1.trans ((mul_le_mul_of_nonneg_left hsum hCpd10).trans_eq (by ring))
  have hG0Mat_le (a c : Fin A.n) : ‖A.G0CutMat hT r a c‖ ≤ M0 := by
    rw [A.G0CutMat_entry, A.valueHolderL_G0CutC2]
    exact (HolderSpace.norm_compSlabSpaceL_apply_le_stationary _).trans (hM0_G0 a c)
  have hGextMat_le (a c : Fin A.n) : ‖A.GextMat hT w r a c‖ ≤ M1 := by
    rw [A.GextMat_entry, A.Gext_def, A.Gbase_def, map_add, map_add,
      A.valueHolderL_G0CutC2, A.valueHolderL_linH1C2]
    have h1 : ‖HolderSpace.compSlabSpaceL (a := 0) (b := T) (A.G0CutHolder r a c)‖ ≤ M0 :=
      (HolderSpace.norm_compSlabSpaceL_apply_le_stationary _).trans (hM0_G0 a c)
    have h2 : ‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one lt *
          HolderSpace.compSlabSpaceL (A.H1CutHolder r a c)‖ ≤ 48 * M0 :=
      (norm_mul_le _ _).trans (mul_le_mul hlt
        ((HolderSpace.norm_compSlabSpaceL_apply_le_stationary _).trans (hM0_H1 a c)) (norm_nonneg _)
        (by norm_num))
    have h3 := hval_rec a c
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    have hnn : 0 ≤ 24 * Cpd1 * Nidx := by positivity
    dsimp only [M1]; linarith
  let _ : Nonempty (slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) :=
    ⟨slabMk 0 ⟨0, left_mem_Icc.2 hT.le⟩⟩
  have hGextInv_le (p q : Fin A.n) : ‖A.GextInv hT hTd hw r p q‖ ≤ Binv := by
    rw [A.GextInv_def]
    have hinv := HolderSpace.norm_matrixInv_le (A.GextMat hT w r)
      A.cDet_pos (A.cDet_le_GextMat_det hT hTd hw r) hM1_ge1 hGextMat_le p q
    have hc_le : A.cDet⁻¹ ≤ cMin⁻¹ := inv_anti₀ hcMin_pos (min_le_left _ _)
    have hc_sq : A.cDet⁻¹ ^ 2 ≤ cMin⁻¹ ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.2 A.cDet_pos.le) hc_le 2
    have hfac : 0 ≤ (A.n.factorial : ℝ) * M1 ^ A.n := by positivity
    simp only [Fintype.card_fin] at hinv
    exact hinv.trans (mul_le_mul_of_nonneg_right
      (add_le_add hc_le (mul_le_mul_of_nonneg_right hc_sq hfac)) hfac)
  have hG0Inv_le (p q : Fin A.n) : ‖A.G0CutInv hT r p q‖ ≤ Binv := by
    rw [A.G0CutInv_def]
    have hM0_M1 : ∀ a c, ‖A.G0CutMat hT r a c‖ ≤ M1 := fun a c ↦ by
      have := hG0Mat_le a c
      have : 0 ≤ 24 * (Cval + Cpd1) * Nidx := by positivity
      dsimp only [M1]; linarith
    have hinv := HolderSpace.norm_matrixInv_le (A.G0CutMat hT r)
      A.cDet0_pos (A.cDet0_le_G0CutMat_det hT r) hM1_ge1 hM0_M1 p q
    have hc_le : A.cDet0⁻¹ ≤ cMin⁻¹ := inv_anti₀ hcMin_pos (min_le_right _ _)
    have hc_sq : A.cDet0⁻¹ ^ 2 ≤ cMin⁻¹ ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.2 A.cDet0_pos.le) hc_le 2
    have hfac : 0 ≤ (A.n.factorial : ℝ) * M1 ^ A.n := by positivity
    simp only [Fintype.card_fin] at hinv
    exact hinv.trans (mul_le_mul_of_nonneg_right
      (add_le_add hc_le (mul_le_mul_of_nonneg_right hc_sq hfac)) hfac)
  have hM0_le_B : M0 ≤ B := by
    have : 0 ≤ 24 * (Cval + Cpd1) * Nidx := by positivity
    exact (by dsimp only [M1]; linarith : M0 ≤ M1).trans (le_max_left _ _)
  have hM1_le_B : M1 ≤ B := le_max_left _ _
  have hBinv_le_B : Binv ≤ B := le_max_right _ _
  refine ⟨fun a c ↦ (hGextMat_le a c).trans hM1_le_B,
    fun p q ↦ (hGextInv_le p q).trans hBinv_le_B, fun m a c ↦ ?_,
    fun a c ↦ (hG0Mat_le a c).trans hM0_le_B,
    fun p q ↦ (hG0Inv_le p q).trans hBinv_le_B, fun m a c ↦ ?_,
    fun p q j k ↦ ?_, fun p q l ↦ ?_, fun m p q l ↦ ?_,
    fun j k ↦ (hM0_H1 j k).trans hM0_le_B,
    fun m j k ↦ (hM0_dH1 m j k).trans hM0_le_B,
    fun p q j k ↦ (hM0_ddH1 p q j k).trans hM0_le_B, ?_⟩
  · rw [A.Gext_def, A.Gbase_def, map_add, map_add, A.pd1L_G0CutC2, A.pd1L_linH1C2]
    have h1 : ‖HolderSpace.compSlabSpaceL (a := 0) (b := T) (A.dG0CutHolder r m a c)‖ ≤ M0 :=
      (HolderSpace.norm_compSlabSpaceL_apply_le_stationary _).trans (hM0_dG0 m a c)
    have h2 : ‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one lt *
          HolderSpace.compSlabSpaceL (A.dH1CutHolder r m a c)‖ ≤ 48 * M0 :=
      (norm_mul_le _ _).trans (mul_le_mul hlt
        ((HolderSpace.norm_compSlabSpaceL_apply_le_stationary _).trans (hM0_dH1 m a c))
        (norm_nonneg _) (by norm_num))
    have h3 := hpd1_rec m a c
    refine (((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_).trans hM1_le_B
    have hnn : 0 ≤ 24 * Cval * Nidx := by positivity
    dsimp only [M1]; linarith
  · rw [A.pd1L_G0CutC2]
    exact ((HolderSpace.norm_compSlabSpaceL_apply_le_stationary _).trans
      (hM0_dG0 m a c)).trans hM0_le_B
  · rw [A.Gbase_def, map_add, A.pd2L_G0CutC2, A.pd2L_linH1C2]
    have h1 : ‖HolderSpace.compSlabSpaceL (a := 0) (b := T) (A.ddG0CutHolder r p q j k)‖ ≤ M0 :=
      (HolderSpace.norm_compSlabSpaceL_apply_le_stationary _).trans (hM0_ddG0 p q j k)
    have h2 : ‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one lt *
          HolderSpace.compSlabSpaceL (A.ddH1CutHolder r p q j k)‖ ≤ 48 * M0 :=
      (norm_mul_le _ _).trans (mul_le_mul hlt
        ((HolderSpace.norm_compSlabSpaceL_apply_le_stationary _).trans (hM0_ddH1 p q j k))
        (norm_nonneg _) (by norm_num))
    refine ((norm_add_le _ _).trans ?_).trans hM1_le_B
    have hnn : 0 ≤ 24 * (Cval + Cpd1) * Nidx := by positivity
    dsimp only [M1]; linarith
  · rw [A.Γ0CutSlab_def]
    exact ((HolderSpace.norm_compSlabSpaceL_apply_le_stationary _).trans
      (hM0_Γ0 p q l)).trans hM0_le_B
  · rw [A.dΓ0CutSlab_def]
    exact ((HolderSpace.norm_compSlabSpaceL_apply_le_stationary _).trans
      (hM0_dΓ0 m p q l)).trans hM0_le_B
  · rw [A.ψSlab_def]
    exact ((HolderSpace.norm_compSlabSpaceL_apply_le_stationary _).trans hM0_ψ).trans hM0_le_B

private theorem norm_Nop_zero_le {T : ℝ} (hT : 0 < T) (hTd : T ≤ A.tDet)
    {B Cglue η ε : ℝ} (hB1 : 1 ≤ B) (hCglue0 : 0 ≤ Cglue) (hη_pos : 0 < η)
    (hB : ∀ r : Fin A.N,
      (∀ a c, ‖A.GextMat hT 0 r a c‖ ≤ B) ∧
      (∀ p q, ‖A.GextInv hT hTd (w := 0) (by simp) r p q‖ ≤ B) ∧
      (∀ m a c, ‖pd1L hT m (A.Gext hT 0 r a c)‖ ≤ B) ∧
      (∀ a c, ‖A.G0CutMat hT r a c‖ ≤ B) ∧
      (∀ p q, ‖A.G0CutInv hT r p q‖ ≤ B) ∧
      (∀ m a c, ‖pd1L hT m (A.G0CutC2 hT r a c)‖ ≤ B) ∧
      (∀ p q j k, ‖pd2L hT p q (A.Gbase hT r j k)‖ ≤ B) ∧
      (∀ p q l, ‖A.Γ0CutSlab hT r p q l‖ ≤ B) ∧
      (∀ m p q l, ‖A.dΓ0CutSlab hT r m p q l‖ ≤ B) ∧
      (∀ j k, ‖A.H1CutHolder r j k‖ ≤ B) ∧
      (∀ m j k, ‖A.dH1CutHolder r m j k‖ ≤ B) ∧
      (∀ p q j k, ‖A.ddH1CutHolder r p q j k‖ ≤ B) ∧
      ‖A.ψSlab hT r‖ ≤ B)
    (hCglue : ‖A.glueYRaw hT‖ ≤ Cglue)
    (hlin_val : ‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one
      (ParabolicC2HolderSpace.linearTime (E := EuclideanSpace ℝ (Fin A.n)) (α := dtAlpha) hT)‖ ≤
      2 * η)
    (hK0_le : ((Cglue + 1) * B * ((A.n : ℝ) ^ 2 *
        (((A.n : ℝ) ^ 2 * B ^ 2) * 2 * B ^ 2 + 2 * B ^ 2) +
        (200 * ((A.n : ℝ) + 1) ^ 6 * B ^ 6) *
          (2 * B + ((A.n : ℝ) ^ 2 * B ^ 2) * 2 * B)) + 1) * η ≤ ε) :
    ‖A.Nop hT hTd 0 (by simp)‖ ≤ ε := by
  let Nn : ℝ := (A.n : ℝ) + 1
  let Kinv : ℝ := (A.n : ℝ) ^ 2 * B ^ 2
  let Klow : ℝ := 200 * Nn ^ 6 * B ^ 6
  let K0 : ℝ := (Cglue + 1) * B * ((A.n : ℝ) ^ 2 * (Kinv * 2 * B ^ 2 + 2 * B ^ 2) +
    Klow * (2 * B + Kinv * 2 * B)) + 1
  let lt := ParabolicC2HolderSpace.linearTime (E := EuclideanSpace ℝ (Fin A.n)) (α := dtAlpha) hT
  have h0w : (‖(0 : A.TensorX hT)‖ : ℝ) ≤ 1 := by simp
  have hNop0 : (A.Nop hT hTd 0 h0w).val =
      A.glueYRaw hT (fun r j k ↦ A.ψSlab hT r * (A.Nraw hT hTd 0 h0w r j k -
        A.N0AtZero hT r j k)) := by
    rw [A.Nop_val, ← A.glueYRaw_mul_ψSlab hT (A.Nraw hT hTd 0 h0w)]
    congr 1; funext r j k
    rw [mul_sub, A.ψSlab_mul_N0AtZero_eq_zero, sub_zero]
  let M0 : ℝ := B * ((A.n : ℝ) ^ 2 * (Kinv * 2 * B ^ 2 + 2 * B ^ 2) +
    Klow * (2 * B + Kinv * 2 * B))
  have hM0_nn : 0 ≤ M0 := by positivity
  have hcomp0 (r : Fin A.N) (j k : Fin A.n) :
      ‖A.ψSlab hT r * (A.Nraw hT hTd 0 h0w r j k - A.N0AtZero hT r j k)‖ ≤ M0 * η := by
    have hBr := hB r
    have hrec0 : ∀ a c, A.recX hT (0 : A.TensorX hT).val r a c = 0 := fun a c ↦ by
      change A.recX hT 0 r a c = 0; simp
    have hG0diff (a c : Fin A.n) :
        ‖A.GextMat hT 0 r a c - A.G0CutMat hT r a c‖ ≤ 2 * B * η := by
      have heq : A.GextMat hT 0 r a c - A.G0CutMat hT r a c =
          ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one lt *
            HolderSpace.compSlabSpaceL (A.H1CutHolder r a c) := by
        rw [A.GextMat_entry, A.G0CutMat_entry, A.Gext_def, A.Gbase_def, hrec0, add_zero,
          map_add, add_sub_cancel_left, A.valueHolderL_linH1C2]
      rw [heq]
      exact (norm_mul_le _ _).trans ((mul_le_mul hlin_val
        ((HolderSpace.norm_compSlabSpaceL_apply_le_stationary _).trans
          (hBr.2.2.2.2.2.2.2.2.2.1 a c))
        (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have hdG0diff (m a c : Fin A.n) :
        ‖pd1L hT m (A.Gext hT 0 r a c) - pd1L hT m (A.G0CutC2 hT r a c)‖ ≤ 2 * B * η := by
      have heq : pd1L hT m (A.Gext hT 0 r a c) - pd1L hT m (A.G0CutC2 hT r a c) =
          ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one lt *
            HolderSpace.compSlabSpaceL (A.dH1CutHolder r m a c) := by
        rw [A.Gext_def, A.Gbase_def, hrec0, add_zero, map_add, add_sub_cancel_left,
          A.pd1L_linH1C2]
      rw [heq]
      exact (norm_mul_le _ _).trans ((mul_le_mul hlin_val
        ((HolderSpace.norm_compSlabSpaceL_apply_le_stationary _).trans
          (hBr.2.2.2.2.2.2.2.2.2.2.1 m a c))
        (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have hGinv0diff (p q : Fin A.n) :
        ‖A.GextInv hT hTd h0w r p q - A.G0CutInv hT r p q‖ ≤ Kinv * (2 * B * η) := by
      rw [A.GextInv_def, A.G0CutInv_def]
      have h := HolderSpace.norm_matrixInv_sub_matrixInv_le (A.GextMat hT 0 r)
        (A.G0CutMat hT r) A.cDet_pos (A.cDet_le_GextMat_det hT hTd h0w r) A.cDet0_pos
        (A.cDet0_le_G0CutMat_det hT r) (zero_le_one.trans hB1)
        (by simpa only [A.GextInv_def] using hBr.2.1)
        (by simpa only [A.G0CutInv_def] using hBr.2.2.2.2.1)
        hG0diff p q
      simp only [Fintype.card_fin] at h
      exact h.trans_eq (by simp only [Kinv]; ring)
    have hlow0 : ‖A.deTurckLowH hT hTd h0w r j k -
        deTurckLowAlg (fun a c ↦ A.G0CutMat hT r a c) (fun p q ↦ A.G0CutInv hT r p q)
          (fun m a c ↦ pd1L hT m (A.G0CutC2 hT r a c))
          (fun p q l ↦ A.Γ0CutSlab hT r p q l)
          (fun m p q l ↦ A.dΓ0CutSlab hT r m p q l) j k‖ ≤
        Klow * (2 * B + Kinv * 2 * B) * η := by
      rw [A.deTurckLowH_def]
      let D0 : ℝ := (2 * B + Kinv * 2 * B) * η
      have hD0_nn : 0 ≤ D0 := by positivity
      have hD0_eq : D0 = 2 * B * η + Kinv * (2 * B * η) := by dsimp only [D0]; ring
      have h1 : ∀ a c, ‖A.GextMat hT 0 r a c - A.G0CutMat hT r a c‖ ≤ D0 := fun a c ↦
        (hG0diff a c).trans (by rw [hD0_eq]; exact le_add_of_nonneg_right (by positivity))
      have h2 : ∀ p q, ‖A.GextInv hT hTd h0w r p q - A.G0CutInv hT r p q‖ ≤ D0 := fun p q ↦
        (hGinv0diff p q).trans (by rw [hD0_eq]; exact le_add_of_nonneg_left (by positivity))
      have h3 : ∀ m a c,
          ‖pd1L hT m (A.Gext hT 0 r a c) - pd1L hT m (A.G0CutC2 hT r a c)‖ ≤ D0 := fun m a c ↦
        (hdG0diff m a c).trans (by rw [hD0_eq]; exact le_add_of_nonneg_right (by positivity))
      exact (norm_deTurckLowAlg_sub_le _ _ _ _ _ _ _ _ hB1 hD0_nn
        hBr.1 hBr.2.2.2.1 hBr.2.1 hBr.2.2.2.2.1 hBr.2.2.1 hBr.2.2.2.2.2.1
        hBr.2.2.2.2.2.2.2.1 hBr.2.2.2.2.2.2.2.2.1 h1 h2 h3 j k).trans_eq (by
          simp only [Klow, Nn, D0]; ring)
    have hprinc0 : ‖(∑ p : Fin A.n, ∑ q : Fin A.n,
          A.GextInv hT hTd h0w r p q * pd2L hT p q (A.Gbase hT r j k)) -
        (∑ p : Fin A.n, ∑ q : Fin A.n,
          A.G0CutInv hT r p q * pd2L hT p q (A.G0CutC2 hT r j k))‖ ≤
        (A.n : ℝ) ^ 2 * (Kinv * 2 * B ^ 2 + 2 * B ^ 2) * η := by
      rw [← Finset.sum_sub_distrib]
      calc _ ≤ ∑ p : Fin A.n, ‖(∑ q : Fin A.n,
              A.GextInv hT hTd h0w r p q * pd2L hT p q (A.Gbase hT r j k)) -
            (∑ q : Fin A.n,
              A.G0CutInv hT r p q * pd2L hT p q (A.G0CutC2 hT r j k))‖ := norm_sum_le _ _
        _ ≤ ∑ p : Fin A.n, ∑ q : Fin A.n,
            ‖A.GextInv hT hTd h0w r p q * pd2L hT p q (A.Gbase hT r j k) -
              A.G0CutInv hT r p q * pd2L hT p q (A.G0CutC2 hT r j k)‖ :=
          Finset.sum_le_sum fun p _ ↦ by rw [← Finset.sum_sub_distrib]; exact norm_sum_le _ _
        _ ≤ ∑ _p : Fin A.n, ∑ _q : Fin A.n, (Kinv * 2 * B ^ 2 + 2 * B ^ 2) * η :=
          Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ by
            have hpd2_diff : ‖pd2L hT p q (A.Gbase hT r j k) -
                pd2L hT p q (A.G0CutC2 hT r j k)‖ ≤ 2 * B * η := by
              rw [A.Gbase_def, map_add, add_sub_cancel_left, A.pd2L_linH1C2]
              exact (norm_mul_le _ _).trans ((mul_le_mul hlin_val
                ((HolderSpace.norm_compSlabSpaceL_apply_le_stationary _).trans
                  (hBr.2.2.2.2.2.2.2.2.2.2.2.1 p q j k))
                (norm_nonneg _) (by positivity)).trans_eq (by ring))
            rw [norm_sub_rev]
            have hmul := norm_mul_sub_mul_le
              (A.G0CutInv hT r p q) (A.GextInv hT hTd h0w r p q)
              (pd2L hT p q (A.G0CutC2 hT r j k)) (pd2L hT p q (A.Gbase hT r j k))
            rw [norm_sub_rev (pd2L hT p q (A.G0CutC2 hT r j k)),
              norm_sub_rev (A.G0CutInv hT r p q)] at hmul
            have ht1 : ‖A.G0CutInv hT r p q‖ *
                ‖pd2L hT p q (A.Gbase hT r j k) - pd2L hT p q (A.G0CutC2 hT r j k)‖ ≤
                B * (2 * B * η) :=
              mul_le_mul (hBr.2.2.2.2.1 p q) hpd2_diff (norm_nonneg _) (zero_le_one.trans hB1)
            have ht2 : ‖A.GextInv hT hTd h0w r p q - A.G0CutInv hT r p q‖ *
                ‖pd2L hT p q (A.Gbase hT r j k)‖ ≤ Kinv * (2 * B * η) * B :=
              mul_le_mul (hGinv0diff p q) (hBr.2.2.2.2.2.2.1 p q j k) (norm_nonneg _)
                (by positivity)
            exact (hmul.trans (add_le_add ht1 ht2)).trans_eq (by ring)
        _ = (A.n : ℝ) ^ 2 * (Kinv * 2 * B ^ 2 + 2 * B ^ 2) * η := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hsplit0 : A.Nraw hT hTd 0 h0w r j k - A.N0AtZero hT r j k =
        ((∑ p : Fin A.n, ∑ q : Fin A.n,
            A.GextInv hT hTd h0w r p q * pd2L hT p q (A.Gbase hT r j k)) -
          (∑ p : Fin A.n, ∑ q : Fin A.n,
            A.G0CutInv hT r p q * pd2L hT p q (A.G0CutC2 hT r j k))) +
        (A.deTurckLowH hT hTd h0w r j k -
          deTurckLowAlg (fun a c ↦ A.G0CutMat hT r a c) (fun p q ↦ A.G0CutInv hT r p q)
            (fun m a c ↦ pd1L hT m (A.G0CutC2 hT r a c))
            (fun p q l ↦ A.Γ0CutSlab hT r p q l)
            (fun m p q l ↦ A.dΓ0CutSlab hT r m p q l) j k) := by
      simp only [A.Nraw_def, A.N0AtZero_def, hrec0, map_zero, mul_zero,
        Finset.sum_const_zero, zero_add]
      abel
    rw [hsplit0]
    have hinner := (norm_add_le _ _).trans (add_le_add hprinc0 hlow0)
    exact (norm_mul_le _ _).trans ((mul_le_mul hBr.2.2.2.2.2.2.2.2.2.2.2.2 hinner
      (norm_nonneg _) (zero_le_one.trans hB1)).trans_eq (by dsimp only [M0]; ring))
  have hnorm_arg : ‖(fun r j k ↦ A.ψSlab hT r * (A.Nraw hT hTd 0 h0w r j k -
      A.N0AtZero hT r j k) : A.AmbY hT)‖ ≤ M0 * η := by
    have hnn : 0 ≤ M0 * η := mul_nonneg hM0_nn hη_pos.le
    rw [pi_norm_le_iff_of_nonneg hnn]; intro r
    rw [pi_norm_le_iff_of_nonneg hnn]; intro j
    rw [pi_norm_le_iff_of_nonneg hnn]; intro k
    exact hcomp0 r j k
  rw [← A.norm_tensorY_val (A.Nop hT hTd 0 h0w), hNop0]
  have h1 := (apply_norm_le_of_opNorm_le (A.glueYRaw hT) hCglue _).trans
    (mul_le_mul_of_nonneg_left hnorm_arg hCglue0)
  have h2 : Cglue * (M0 * η) ≤ K0 * η := by
    have hle : Cglue * M0 ≤ K0 := by
      have hCG : Cglue ≤ Cglue + 1 := by linarith
      dsimp only [K0, M0]
      nlinarith
    exact (mul_le_mul_of_nonneg_right hle hη_pos.le).trans_eq' (by ring)
  exact h1.trans (h2.trans hK0_le)

private theorem norm_Nop_sub_le {T : ℝ} (hT : 0 < T) (hTd : T ≤ A.tDet)
    {B Cglue Cpd2 Kdiff η ε : ℝ}
    (hB1 : 1 ≤ B) (hCglue0 : 0 ≤ Cglue) (hCpd20 : 0 ≤ Cpd2) (hKdiff0 : 0 ≤ Kdiff)
    (hη_pos : 0 < η)
    (hB : ∀ {w : A.TensorX hT} (hw : ‖w‖ ≤ 1) (r : Fin A.N),
      (∀ a c, ‖A.GextMat hT w r a c‖ ≤ B) ∧
      (∀ p q, ‖A.GextInv hT hTd hw r p q‖ ≤ B) ∧
      (∀ m a c, ‖pd1L hT m (A.Gext hT w r a c)‖ ≤ B) ∧
      (∀ a c, ‖A.G0CutMat hT r a c‖ ≤ B) ∧
      (∀ p q, ‖A.G0CutInv hT r p q‖ ≤ B) ∧
      (∀ m a c, ‖pd1L hT m (A.G0CutC2 hT r a c)‖ ≤ B) ∧
      (∀ p q j k, ‖pd2L hT p q (A.Gbase hT r j k)‖ ≤ B) ∧
      (∀ p q l, ‖A.Γ0CutSlab hT r p q l‖ ≤ B) ∧
      (∀ m p q l, ‖A.dΓ0CutSlab hT r m p q l‖ ≤ B) ∧
      (∀ j k, ‖A.H1CutHolder r j k‖ ≤ B) ∧
      (∀ m j k, ‖A.dH1CutHolder r m j k‖ ≤ B) ∧
      (∀ p q j k, ‖A.ddH1CutHolder r p q j k‖ ≤ B) ∧
      ‖A.ψSlab hT r‖ ≤ B)
    (hCglue : ‖A.glueYRaw hT‖ ≤ Cglue)
    (hCpd2 : ∀ (u : A.AmbX hT) (s : Fin A.N) (p q j k : Fin A.n),
      ‖pd2L hT p q (A.recX hT u s j k)‖ ≤ Cpd2 * ‖u‖)
    (hlin_val : ‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one
      (ParabolicC2HolderSpace.linearTime (E := EuclideanSpace ℝ (Fin A.n)) (α := dtAlpha) hT)‖ ≤
      2 * η)
    (hrec_lo : ∀ (u : A.TensorX hT) (r : Fin A.N) (m a c : Fin A.n),
      ‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (A.recX hT u.val r a c)‖ ≤
          Kdiff * η * ‖u‖ ∧
        ‖pd1L hT m (A.recX hT u.val r a c)‖ ≤ Kdiff * η * ‖u‖)
    (hKlip_le : ((Cglue + 1) * B * ((A.n : ℝ) ^ 2 *
        (((A.n : ℝ) ^ 2 * B ^ 2) * (2 * B + Kdiff) * Cpd2 +
          ((A.n : ℝ) ^ 2 * B ^ 2) * Kdiff * Cpd2 +
          ((A.n : ℝ) ^ 2 * B ^ 2) * Kdiff * B) +
        (200 * ((A.n : ℝ) + 1) ^ 6 * B ^ 6) *
          (Kdiff + ((A.n : ℝ) ^ 2 * B ^ 2) * Kdiff)) + 1) * η ≤ ε)
    (w₁ w₂ : A.TensorX hT) (hw₁ : ‖w₁‖ ≤ 1) (hw₂ : ‖w₂‖ ≤ 1) :
    ‖A.Nop hT hTd w₁ hw₁ - A.Nop hT hTd w₂ hw₂‖ ≤ ε * ‖w₁ - w₂‖ := by
  let Nn : ℝ := (A.n : ℝ) + 1
  let Kinv : ℝ := (A.n : ℝ) ^ 2 * B ^ 2
  let Klow : ℝ := 200 * Nn ^ 6 * B ^ 6
  let Klip : ℝ := (Cglue + 1) * B *
    ((A.n : ℝ) ^ 2 * (Kinv * (2 * B + Kdiff) * Cpd2 + Kinv * Kdiff * Cpd2 +
      Kinv * Kdiff * B) + Klow * (Kdiff + Kinv * Kdiff)) + 1
  let lt := ParabolicC2HolderSpace.linearTime (E := EuclideanSpace ℝ (Fin A.n)) (α := dtAlpha) hT
  have hNop_diff : (A.Nop hT hTd w₁ hw₁ - A.Nop hT hTd w₂ hw₂).val =
      A.glueYRaw hT (fun r j k ↦ A.ψSlab hT r *
        (A.Nraw hT hTd w₁ hw₁ r j k - A.Nraw hT hTd w₂ hw₂ r j k)) := by
    rw [Submodule.coe_sub, A.Nop_val, A.Nop_val, ← map_sub, ← A.glueYRaw_mul_ψSlab hT]
    rfl
  have hw_nn : 0 ≤ ‖w₁ - w₂‖ := A.norm_tensorX_nonneg (w₁ - w₂)
  let Mlip : ℝ := B * ((A.n : ℝ) ^ 2 * (Kinv * (2 * B + Kdiff) * Cpd2 + Kinv * Kdiff * Cpd2 +
    Kinv * Kdiff * B) + Klow * (Kdiff + Kinv * Kdiff))
  have hMlip_nn : 0 ≤ Mlip := by positivity
  have hcomp_diff (r : Fin A.N) (j k : Fin A.n) :
      ‖A.ψSlab hT r * (A.Nraw hT hTd w₁ hw₁ r j k - A.Nraw hT hTd w₂ hw₂ r j k)‖ ≤
        Mlip * η * ‖w₁ - w₂‖ := by
    have hB1r := hB hw₁ r
    have hB2r := hB hw₂ r
    have hGdiff (a c : Fin A.n) :
        ‖A.GextMat hT w₁ r a c - A.GextMat hT w₂ r a c‖ ≤ Kdiff * η * ‖w₁ - w₂‖ := by
      have heq : A.GextMat hT w₁ r a c - A.GextMat hT w₂ r a c =
          ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one
            (A.recX hT (w₁ - w₂).val r a c) := by
        rw [A.GextMat_entry, A.GextMat_entry, A.Gext_def, A.Gext_def, map_add, map_add,
          add_sub_add_left_eq_sub, ← map_sub]
        congr 1
        change A.recX hT w₁.val r a c - A.recX hT w₂.val r a c = A.recX hT (w₁.val - w₂.val) r a c
        rw [map_sub]; rfl
      rw [heq]
      exact (hrec_lo (w₁ - w₂) r a a c).1
    have hdGdiff (m a c : Fin A.n) :
        ‖pd1L hT m (A.Gext hT w₁ r a c) - pd1L hT m (A.Gext hT w₂ r a c)‖ ≤
          Kdiff * η * ‖w₁ - w₂‖ := by
      have heq : pd1L hT m (A.Gext hT w₁ r a c) - pd1L hT m (A.Gext hT w₂ r a c) =
          pd1L hT m (A.recX hT (w₁ - w₂).val r a c) := by
        rw [A.Gext_def, A.Gext_def, map_add, map_add, add_sub_add_left_eq_sub, ← map_sub]
        congr 1
        change A.recX hT w₁.val r a c - A.recX hT w₂.val r a c = A.recX hT (w₁.val - w₂.val) r a c
        rw [map_sub]; rfl
      rw [heq]
      exact (hrec_lo (w₁ - w₂) r m a c).2
    have hGinv_diff (p q : Fin A.n) :
        ‖A.GextInv hT hTd hw₁ r p q - A.GextInv hT hTd hw₂ r p q‖ ≤
          Kinv * Kdiff * η * ‖w₁ - w₂‖ := by
      rw [A.GextInv_def, A.GextInv_def]
      have h := HolderSpace.norm_matrixInv_sub_matrixInv_le (A.GextMat hT w₁ r)
        (A.GextMat hT w₂ r) A.cDet_pos (A.cDet_le_GextMat_det hT hTd hw₁ r)
        A.cDet_pos (A.cDet_le_GextMat_det hT hTd hw₂ r) (zero_le_one.trans hB1)
        (by simpa only [A.GextInv_def] using hB1r.2.1)
        (by simpa only [A.GextInv_def] using hB2r.2.1) hGdiff p q
      simp only [Fintype.card_fin] at h
      exact h.trans_eq (by simp only [Kinv]; ring)
    have hG1_sub_G0 (a c : Fin A.n) :
        ‖A.GextMat hT w₁ r a c - A.G0CutMat hT r a c‖ ≤ (2 * B + Kdiff) * η := by
      have heq : A.GextMat hT w₁ r a c - A.G0CutMat hT r a c =
          ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one lt *
            HolderSpace.compSlabSpaceL (A.H1CutHolder r a c) +
          ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (A.recX hT w₁.val r a c) := by
        rw [A.GextMat_entry, A.G0CutMat_entry, A.Gext_def, A.Gbase_def, map_add, map_add,
          A.valueHolderL_linH1C2]
        abel
      rw [heq]
      have h1 : ‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one lt *
          HolderSpace.compSlabSpaceL (A.H1CutHolder r a c)‖ ≤ 2 * B * η :=
        (norm_mul_le _ _).trans ((mul_le_mul hlin_val
          ((HolderSpace.norm_compSlabSpaceL_apply_le_stationary _).trans
            (hB1r.2.2.2.2.2.2.2.2.2.1 a c))
          (norm_nonneg _) (by positivity)).trans_eq (by ring))
      have h2 : ‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (A.recX hT w₁.val r a c)‖ ≤
          Kdiff * η :=
        (hrec_lo w₁ r a a c).1.trans
          ((mul_le_mul_of_nonneg_left hw₁ (by positivity)).trans_eq (mul_one _))
      exact (norm_add_le _ _).trans (by rw [add_mul]; linarith)
    have hGinv1_sub_G0Inv (p q : Fin A.n) :
        ‖A.GextInv hT hTd hw₁ r p q - A.G0CutInv hT r p q‖ ≤ Kinv * (2 * B + Kdiff) * η := by
      rw [A.GextInv_def, A.G0CutInv_def]
      have h := HolderSpace.norm_matrixInv_sub_matrixInv_le (A.GextMat hT w₁ r)
        (A.G0CutMat hT r) A.cDet_pos (A.cDet_le_GextMat_det hT hTd hw₁ r)
        A.cDet0_pos (A.cDet0_le_G0CutMat_det hT r) (zero_le_one.trans hB1)
        (by simpa only [A.GextInv_def] using hB1r.2.1)
        (by simpa only [A.G0CutInv_def] using hB1r.2.2.2.2.1) hG1_sub_G0 p q
      simp only [Fintype.card_fin] at h
      exact h.trans_eq (by simp only [Kinv]; ring)
    have hpd2_diff (p q : Fin A.n) :
        ‖pd2L hT p q (A.recX hT w₁.val r j k) - pd2L hT p q (A.recX hT w₂.val r j k)‖ ≤
          Cpd2 * ‖w₁ - w₂‖ := by
      have heq : pd2L hT p q (A.recX hT w₁.val r j k) - pd2L hT p q (A.recX hT w₂.val r j k) =
          pd2L hT p q (A.recX hT (w₁ - w₂).val r j k) := by
        rw [← map_sub]; congr 1
        change A.recX hT w₁.val r j k - A.recX hT w₂.val r j k = A.recX hT (w₁.val - w₂.val) r j k
        rw [map_sub]; rfl
      rw [heq, ← A.norm_tensorX_val (w₁ - w₂)]
      exact hCpd2 (w₁ - w₂).val r p q j k
    have hpd2_w2 (p q : Fin A.n) : ‖pd2L hT p q (A.recX hT w₂.val r j k)‖ ≤ Cpd2 := by
      have h1 := hCpd2 w₂.val r p q j k
      rw [A.norm_tensorX_val w₂] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left hw₂ hCpd20).trans_eq (mul_one _))
    have ht1 : ‖A.ψSlab hT r *
        ((∑ p : Fin A.n, ∑ q : Fin A.n,
            (A.GextInv hT hTd hw₁ r p q - A.a0Slab hT r p q) *
              pd2L hT p q (A.recX hT w₁.val r j k)) -
          (∑ p : Fin A.n, ∑ q : Fin A.n,
            (A.GextInv hT hTd hw₂ r p q - A.a0Slab hT r p q) *
              pd2L hT p q (A.recX hT w₂.val r j k)))‖ ≤
        B * (A.n : ℝ) ^ 2 * (Kinv * (2 * B + Kdiff) * Cpd2 + Kinv * Kdiff * Cpd2) *
          η * ‖w₁ - w₂‖ := by
      have hrewrite : A.ψSlab hT r *
          ((∑ p : Fin A.n, ∑ q : Fin A.n,
              (A.GextInv hT hTd hw₁ r p q - A.a0Slab hT r p q) *
                pd2L hT p q (A.recX hT w₁.val r j k)) -
            (∑ p : Fin A.n, ∑ q : Fin A.n,
              (A.GextInv hT hTd hw₂ r p q - A.a0Slab hT r p q) *
                pd2L hT p q (A.recX hT w₂.val r j k))) =
          ∑ p : Fin A.n, ∑ q : Fin A.n,
            (A.ψSlab hT r * (A.GextInv hT hTd hw₁ r p q - A.G0CutInv hT r p q) *
                (pd2L hT p q (A.recX hT w₁.val r j k) - pd2L hT p q (A.recX hT w₂.val r j k)) +
              A.ψSlab hT r * (A.GextInv hT hTd hw₁ r p q - A.GextInv hT hTd hw₂ r p q) *
                pd2L hT p q (A.recX hT w₂.val r j k)) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have h0 := A.ψSlab_mul_G0CutInv_sub_a0Slab_eq_zero hT r p q
        have hsub : A.ψSlab hT r * (A.GextInv hT hTd hw₁ r p q - A.a0Slab hT r p q) =
            A.ψSlab hT r * (A.GextInv hT hTd hw₁ r p q - A.G0CutInv hT r p q) := by
          have : A.ψSlab hT r * (A.GextInv hT hTd hw₁ r p q - A.a0Slab hT r p q) -
              A.ψSlab hT r * (A.GextInv hT hTd hw₁ r p q - A.G0CutInv hT r p q) =
              A.ψSlab hT r * (A.G0CutInv hT r p q - A.a0Slab hT r p q) := by ring
          rw [h0] at this; exact sub_eq_zero.1 this
        calc A.ψSlab hT r *
              ((A.GextInv hT hTd hw₁ r p q - A.a0Slab hT r p q) *
                  pd2L hT p q (A.recX hT w₁.val r j k) -
                (A.GextInv hT hTd hw₂ r p q - A.a0Slab hT r p q) *
                  pd2L hT p q (A.recX hT w₂.val r j k))
            = A.ψSlab hT r * (A.GextInv hT hTd hw₁ r p q - A.a0Slab hT r p q) *
                (pd2L hT p q (A.recX hT w₁.val r j k) - pd2L hT p q (A.recX hT w₂.val r j k)) +
              A.ψSlab hT r * (A.GextInv hT hTd hw₁ r p q - A.GextInv hT hTd hw₂ r p q) *
                pd2L hT p q (A.recX hT w₂.val r j k) := by ring
          _ = _ := by rw [hsub]
      rw [hrewrite]
      calc _ ≤ ∑ p : Fin A.n, ∑ q : Fin A.n,
            ‖A.ψSlab hT r * (A.GextInv hT hTd hw₁ r p q - A.G0CutInv hT r p q) *
                (pd2L hT p q (A.recX hT w₁.val r j k) - pd2L hT p q (A.recX hT w₂.val r j k)) +
              A.ψSlab hT r * (A.GextInv hT hTd hw₁ r p q - A.GextInv hT hTd hw₂ r p q) *
                pd2L hT p q (A.recX hT w₂.val r j k)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
        _ ≤ ∑ _p : Fin A.n, ∑ _q : Fin A.n,
            B * (Kinv * (2 * B + Kdiff) * Cpd2 + Kinv * Kdiff * Cpd2) * η * ‖w₁ - w₂‖ :=
          Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ by
            have ha : ‖A.ψSlab hT r * (A.GextInv hT hTd hw₁ r p q - A.G0CutInv hT r p q) *
                (pd2L hT p q (A.recX hT w₁.val r j k) - pd2L hT p q (A.recX hT w₂.val r j k))‖ ≤
                B * (Kinv * (2 * B + Kdiff) * η) * (Cpd2 * ‖w₁ - w₂‖) :=
              (norm_mul_le _ _).trans (mul_le_mul
                ((norm_mul_le _ _).trans (mul_le_mul hB1r.2.2.2.2.2.2.2.2.2.2.2.2
                  (hGinv1_sub_G0Inv p q) (norm_nonneg _) (zero_le_one.trans hB1)))
                (hpd2_diff p q) (norm_nonneg _) (by positivity))
            have hb : ‖A.ψSlab hT r *
                (A.GextInv hT hTd hw₁ r p q - A.GextInv hT hTd hw₂ r p q) *
                pd2L hT p q (A.recX hT w₂.val r j k)‖ ≤
                B * (Kinv * Kdiff * η * ‖w₁ - w₂‖) * Cpd2 :=
              (norm_mul_le _ _).trans (mul_le_mul
                ((norm_mul_le _ _).trans (mul_le_mul hB1r.2.2.2.2.2.2.2.2.2.2.2.2
                  (hGinv_diff p q) (norm_nonneg _) (zero_le_one.trans hB1)))
                (hpd2_w2 p q) (norm_nonneg _) (by positivity))
            exact ((norm_add_le _ _).trans (add_le_add ha hb)).trans_eq (by ring)
        _ = B * (A.n : ℝ) ^ 2 * (Kinv * (2 * B + Kdiff) * Cpd2 + Kinv * Kdiff * Cpd2) *
            η * ‖w₁ - w₂‖ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have ht2 : ‖A.ψSlab hT r *
        ((∑ p : Fin A.n, ∑ q : Fin A.n,
            A.GextInv hT hTd hw₁ r p q * pd2L hT p q (A.Gbase hT r j k)) -
          (∑ p : Fin A.n, ∑ q : Fin A.n,
            A.GextInv hT hTd hw₂ r p q * pd2L hT p q (A.Gbase hT r j k)))‖ ≤
        B * (A.n : ℝ) ^ 2 * (Kinv * Kdiff * B) * η * ‖w₁ - w₂‖ := by
      have hsum : ‖(∑ p : Fin A.n, ∑ q : Fin A.n,
            A.GextInv hT hTd hw₁ r p q * pd2L hT p q (A.Gbase hT r j k)) -
          (∑ p : Fin A.n, ∑ q : Fin A.n,
            A.GextInv hT hTd hw₂ r p q * pd2L hT p q (A.Gbase hT r j k))‖ ≤
          (A.n : ℝ) ^ 2 * (Kinv * Kdiff * B) * η * ‖w₁ - w₂‖ := by
        rw [← Finset.sum_sub_distrib]
        calc _ ≤ ∑ p : Fin A.n, ∑ q : Fin A.n,
              ‖(A.GextInv hT hTd hw₁ r p q - A.GextInv hT hTd hw₂ r p q) *
                pd2L hT p q (A.Gbase hT r j k)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ by
              rw [← Finset.sum_sub_distrib]
              exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ by rw [sub_mul]))
          _ ≤ ∑ _p : Fin A.n, ∑ _q : Fin A.n, (Kinv * Kdiff * B) * η * ‖w₁ - w₂‖ :=
            Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦
              (norm_mul_le _ _).trans ((mul_le_mul (hGinv_diff p q)
                (hB1r.2.2.2.2.2.2.1 p q j k) (norm_nonneg _) (by positivity)).trans_eq (by ring))
          _ = (A.n : ℝ) ^ 2 * (Kinv * Kdiff * B) * η * ‖w₁ - w₂‖ := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
      exact (norm_mul_le _ _).trans ((mul_le_mul hB1r.2.2.2.2.2.2.2.2.2.2.2.2 hsum
        (norm_nonneg _) (zero_le_one.trans hB1)).trans_eq (by ring))
    have ht3 : ‖A.ψSlab hT r *
        (A.deTurckLowH hT hTd hw₁ r j k - A.deTurckLowH hT hTd hw₂ r j k)‖ ≤
        B * (Klow * (Kdiff + Kinv * Kdiff)) * η * ‖w₁ - w₂‖ := by
      rw [A.deTurckLowH_def, A.deTurckLowH_def]
      let Dd : ℝ := (Kdiff + Kinv * Kdiff) * η * ‖w₁ - w₂‖
      have hDd_nn : 0 ≤ Dd := by positivity
      have hDd_eq : Dd = Kdiff * η * ‖w₁ - w₂‖ + Kinv * Kdiff * η * ‖w₁ - w₂‖ := by
        dsimp only [Dd]; ring
      have h1 : ∀ a c, ‖A.GextMat hT w₁ r a c - A.GextMat hT w₂ r a c‖ ≤ Dd := fun a c ↦
        (hGdiff a c).trans (by rw [hDd_eq]; exact le_add_of_nonneg_right (by positivity))
      have h2 : ∀ p q, ‖A.GextInv hT hTd hw₁ r p q - A.GextInv hT hTd hw₂ r p q‖ ≤ Dd :=
        fun p q ↦ (hGinv_diff p q).trans (by
          rw [hDd_eq]; exact le_add_of_nonneg_left (by positivity))
      have h3 : ∀ m a c,
          ‖pd1L hT m (A.Gext hT w₁ r a c) - pd1L hT m (A.Gext hT w₂ r a c)‖ ≤ Dd := fun m a c ↦
        (hdGdiff m a c).trans (by rw [hDd_eq]; exact le_add_of_nonneg_right (by positivity))
      have hlow : ‖deTurckLowAlg (fun a c ↦ A.GextMat hT w₁ r a c)
              (fun p q ↦ A.GextInv hT hTd hw₁ r p q)
              (fun m a c ↦ pd1L hT m (A.Gext hT w₁ r a c))
              (fun p q l ↦ A.Γ0CutSlab hT r p q l)
              (fun m p q l ↦ A.dΓ0CutSlab hT r m p q l) j k -
            deTurckLowAlg (fun a c ↦ A.GextMat hT w₂ r a c)
              (fun p q ↦ A.GextInv hT hTd hw₂ r p q)
              (fun m a c ↦ pd1L hT m (A.Gext hT w₂ r a c))
              (fun p q l ↦ A.Γ0CutSlab hT r p q l)
              (fun m p q l ↦ A.dΓ0CutSlab hT r m p q l) j k‖ ≤
            Klow * (Kdiff + Kinv * Kdiff) * η * ‖w₁ - w₂‖ :=
        (norm_deTurckLowAlg_sub_le _ _ _ _ _ _ _ _ hB1 hDd_nn
          hB1r.1 hB2r.1 hB1r.2.1 hB2r.2.1 hB1r.2.2.1 hB2r.2.2.1
          hB1r.2.2.2.2.2.2.2.1 hB1r.2.2.2.2.2.2.2.2.1 h1 h2 h3 j k).trans_eq (by
            simp only [Klow, Nn, Dd]; ring)
      exact (norm_mul_le _ _).trans ((mul_le_mul hB1r.2.2.2.2.2.2.2.2.2.2.2.2 hlow
        (norm_nonneg _) (zero_le_one.trans hB1)).trans_eq (by ring))
    have hsplit : A.ψSlab hT r * (A.Nraw hT hTd w₁ hw₁ r j k - A.Nraw hT hTd w₂ hw₂ r j k) =
        A.ψSlab hT r * ((∑ p : Fin A.n, ∑ q : Fin A.n,
            (A.GextInv hT hTd hw₁ r p q - A.a0Slab hT r p q) *
              pd2L hT p q (A.recX hT w₁.val r j k)) -
          (∑ p : Fin A.n, ∑ q : Fin A.n,
            (A.GextInv hT hTd hw₂ r p q - A.a0Slab hT r p q) *
              pd2L hT p q (A.recX hT w₂.val r j k))) +
        A.ψSlab hT r * ((∑ p : Fin A.n, ∑ q : Fin A.n,
            A.GextInv hT hTd hw₁ r p q * pd2L hT p q (A.Gbase hT r j k)) -
          (∑ p : Fin A.n, ∑ q : Fin A.n,
            A.GextInv hT hTd hw₂ r p q * pd2L hT p q (A.Gbase hT r j k))) +
        A.ψSlab hT r * (A.deTurckLowH hT hTd hw₁ r j k - A.deTurckLowH hT hTd hw₂ r j k) := by
      simp only [A.Nraw_def]; ring
    rw [hsplit]
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    exact (add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by dsimp only [Mlip]; ring)
  have hnorm_arg : ‖(fun r j k ↦ A.ψSlab hT r *
      (A.Nraw hT hTd w₁ hw₁ r j k - A.Nraw hT hTd w₂ hw₂ r j k) : A.AmbY hT)‖ ≤
      Mlip * η * ‖w₁ - w₂‖ := by
    have hnn : 0 ≤ Mlip * η * ‖w₁ - w₂‖ := mul_nonneg (mul_nonneg hMlip_nn hη_pos.le) hw_nn
    rw [pi_norm_le_iff_of_nonneg hnn]; intro r
    rw [pi_norm_le_iff_of_nonneg hnn]; intro j
    rw [pi_norm_le_iff_of_nonneg hnn]; intro k
    exact hcomp_diff r j k
  rw [← A.norm_tensorY_val (A.Nop hT hTd w₁ hw₁ - A.Nop hT hTd w₂ hw₂), hNop_diff]
  have h1 := (apply_norm_le_of_opNorm_le (A.glueYRaw hT) hCglue _).trans
    (mul_le_mul_of_nonneg_left hnorm_arg hCglue0)
  have h2 : Cglue * (Mlip * η * ‖w₁ - w₂‖) ≤ Klip * η * ‖w₁ - w₂‖ := by
    have hle : Cglue * Mlip ≤ Klip := by
      have hCG : Cglue ≤ Cglue + 1 := by linarith
      dsimp only [Klip, Mlip]; nlinarith
    calc Cglue * (Mlip * η * ‖w₁ - w₂‖) = (Cglue * Mlip) * (η * ‖w₁ - w₂‖) := by ring
      _ ≤ Klip * (η * ‖w₁ - w₂‖) := mul_le_mul_of_nonneg_right hle (mul_nonneg hη_pos.le hw_nn)
      _ = Klip * η * ‖w₁ - w₂‖ := by ring
  have h3 : Klip * η * ‖w₁ - w₂‖ ≤ ε * ‖w₁ - w₂‖ :=
    mul_le_mul_of_nonneg_right hKlip_le hw_nn
  exact h1.trans (h2.trans h3)

/-- **Small-Time Contraction Bounds for `Nop`**: for every `ε > 0`, there exists
`T₁ ∈ (0, A.tDet]` such that for all `0 < T ≤ T₁`, `‖Nop 0‖ ≤ ε` and `Nop` is `ε`-Lipschitz
on the closed unit ball `{w : TensorX hT | ‖w‖ ≤ 1}`. -/
theorem exists_small_time_Nop_bounds {ε : ℝ} (hε : 0 < ε) :
    ∃ T₁ : ℝ, 0 < T₁ ∧ T₁ ≤ A.tDet ∧ ∀ {T : ℝ} (hT : 0 < T) (_hT1 : T ≤ T₁)
      (hTd : T ≤ A.tDet),
      ‖A.Nop hT hTd 0 (by simp)‖ ≤ ε ∧
      ∀ (w₁ w₂ : A.TensorX hT) (hw₁ : ‖w₁‖ ≤ 1) (hw₂ : ‖w₂‖ ≤ 1),
        ‖A.Nop hT hTd w₁ hw₁ - A.Nop hT hTd w₂ hw₂‖ ≤ ε * ‖w₁ - w₂‖ := by
  obtain ⟨B, hB1, hB⟩ := A.exists_Gext_uniform_bounds
  obtain ⟨Cglue, hCglue0, hCglue⟩ := A.exists_norm_glueYRaw_le
  obtain ⟨Cval, hCval0, hCval⟩ := A.norm_valueHolderL_recX_le
  obtain ⟨Cpd1, hCpd10, hCpd1⟩ := A.norm_pd1L_recX_le
  obtain ⟨Cpd2, hCpd20, hCpd2⟩ := A.norm_pd2L_recX_le
  let Nidx : ℝ := (A.N : ℝ) * (A.n : ℝ) * (A.n : ℝ)
  let Nn : ℝ := (A.n : ℝ) + 1
  let Kinv : ℝ := (A.n : ℝ) ^ 2 * B ^ 2
  let Klow : ℝ := 200 * Nn ^ 6 * B ^ 6
  let K0 : ℝ := (Cglue + 1) * B * ((A.n : ℝ) ^ 2 * (Kinv * 2 * B ^ 2 + 2 * B ^ 2) +
    Klow * (2 * B + Kinv * 2 * B)) + 1
  let Kdiff : ℝ := (Cval + Cpd1 + 1) * (Nidx + 1)
  let Klip : ℝ := (Cglue + 1) * B *
    ((A.n : ℝ) ^ 2 * (Kinv * (2 * B + Kdiff) * Cpd2 + Kinv * Kdiff * Cpd2 +
      Kinv * Kdiff * B) + Klow * (Kdiff + Kinv * Kdiff)) + 1
  have hKdiff0 : 0 ≤ Kdiff := by positivity
  have hK0_pos : 0 < K0 := by positivity
  have hKlip_pos : 0 < Klip := by positivity
  let η : ℝ := min (ε / K0) (ε / Klip)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hK0_le : K0 * η ≤ ε :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hK0_pos.le).trans_eq
      (mul_div_cancel₀ ε hK0_pos.ne')
  have hKlip_le : Klip * η ≤ ε :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hKlip_pos.le).trans_eq
      (mul_div_cancel₀ ε hKlip_pos.ne')
  obtain ⟨δ, hδ_pos, hδ⟩ := ParabolicC2HolderSpace.exists_small_time_lower_order_le
    (E := EuclideanSpace ℝ (Fin A.n)) (F := ℝ) dtAlpha_lt_one (η := η) hη_pos
  let T₁ : ℝ := min A.tDet δ
  have hT₁_pos : 0 < T₁ := lt_min A.tDet_pos hδ_pos
  have hT₁_le : T₁ ≤ A.tDet := min_le_left _ _
  refine ⟨T₁, hT₁_pos, hT₁_le, fun {T} hT hT1 hTd ↦ ?_⟩
  have hTδ : T - 0 ≤ δ := by
    have hle : T ≤ δ := hT1.trans (min_le_right _ _)
    rwa [sub_zero]
  have hT_le1 : T ≤ 1 := hTd.trans A.tDet_le_one
  have hlin_val : ‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one
      (ParabolicC2HolderSpace.linearTime (E := EuclideanSpace ℝ (Fin A.n)) (α := dtAlpha) hT)‖ ≤
      2 * η := by
    let lt := ParabolicC2HolderSpace.linearTime (E := EuclideanSpace ℝ (Fin A.n)) (α := dtAlpha) hT
    have h0 : ParabolicC2HolderSpace.spatialTraceL ⟨0, left_mem_Icc.2 hT.le⟩ lt = 0 := by
      ext z; simp [lt]
    have hlo := hδ hTδ lt h0
    have hnl : ‖lt‖ ≤ 2 := by dsimp only [lt]; exact norm_linearTime_le (n := A.n) hT hT_le1
    calc ‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one lt‖
        ≤ ‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one lt‖ +
            ‖ParabolicC2HolderSpace.spatialFDerivHolderL dtAlpha_le_one lt‖ :=
          le_add_of_nonneg_right (norm_nonneg _)
      _ ≤ η * ‖lt‖ := hlo
      _ ≤ η * 2 := mul_le_mul_of_nonneg_left hnl hη_pos.le
      _ = 2 * η := mul_comm _ _
  have hrec_lo (u : A.TensorX hT) (r : Fin A.N) (m a c : Fin A.n) :
      ‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (A.recX hT u.val r a c)‖ ≤
          Kdiff * η * ‖u‖ ∧
        ‖pd1L hT m (A.recX hT u.val r a c)‖ ≤ Kdiff * η * ‖u‖ := by
    have hu_nn : 0 ≤ ‖u‖ := A.norm_tensorX_nonneg u
    have hcomp (s : Fin A.N) (a' c' : Fin A.n) :
        ‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (u.val s a' c')‖ +
          ‖ParabolicC2HolderSpace.spatialFDerivHolderL dtAlpha_le_one (u.val s a' c')‖ ≤
        η * ‖u‖ := by
      have hlo := hδ hTδ (u.val s a' c') (DeTurckAtlas.TensorX.spatialTrace_zero A u s a' c')
      have hle : ‖u.val s a' c'‖ ≤ ‖u‖ := by
        have h1 : ‖u.val s a' c'‖ ≤ ‖u.val‖ :=
          ((norm_le_pi_norm (u.val s a') c').trans (norm_le_pi_norm (u.val s) a')).trans
            (norm_le_pi_norm u.val s)
        rwa [A.norm_tensorX_val u] at h1
      exact hlo.trans (mul_le_mul_of_nonneg_left hle hη_pos.le)
    have hsum1 : ∑ s : Fin A.N, ∑ a' : Fin A.n, ∑ c' : Fin A.n,
          ‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (u.val s a' c')‖ ≤
        Nidx * (η * ‖u‖) := by
      calc _ ≤ ∑ _s : Fin A.N, ∑ _a' : Fin A.n, ∑ _c' : Fin A.n, (η * ‖u‖) :=
            Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a' _ ↦
              Finset.sum_le_sum fun c' _ ↦
                (le_add_of_nonneg_right (norm_nonneg _)).trans (hcomp s a' c')
        _ = Nidx * (η * ‖u‖) := by simp [Nidx, Finset.sum_const, nsmul_eq_mul]; ring
    have hsum2 : ∑ s : Fin A.N, ∑ a' : Fin A.n, ∑ c' : Fin A.n,
          (‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (u.val s a' c')‖ +
            ‖ParabolicC2HolderSpace.spatialFDerivHolderL dtAlpha_le_one (u.val s a' c')‖) ≤
        Nidx * (η * ‖u‖) := by
      calc _ ≤ ∑ _s : Fin A.N, ∑ _a' : Fin A.n, ∑ _c' : Fin A.n, (η * ‖u‖) :=
            Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a' _ ↦
              Finset.sum_le_sum fun c' _ ↦ hcomp s a' c'
        _ = Nidx * (η * ‖u‖) := by simp [Nidx, Finset.sum_const, nsmul_eq_mul]; ring
    have hCK1 : Cval * Nidx ≤ Kdiff :=
      mul_le_mul (by linarith : Cval ≤ Cval + Cpd1 + 1) (by linarith : Nidx ≤ Nidx + 1)
        (by positivity) (by positivity)
    have hCK2 : Cpd1 * Nidx ≤ Kdiff :=
      mul_le_mul (by linarith : Cpd1 ≤ Cval + Cpd1 + 1) (by linarith : Nidx ≤ Nidx + 1)
        (by positivity) (by positivity)
    constructor
    · calc _ ≤ Cval * (Nidx * (η * ‖u‖)) :=
            (hCval hT u.val r a c).trans (mul_le_mul_of_nonneg_left hsum1 hCval0)
        _ = (Cval * Nidx) * (η * ‖u‖) := by ring
        _ ≤ Kdiff * (η * ‖u‖) := mul_le_mul_of_nonneg_right hCK1 (mul_nonneg hη_pos.le hu_nn)
        _ = Kdiff * η * ‖u‖ := by ring
    · calc _ ≤ Cpd1 * (Nidx * (η * ‖u‖)) :=
            (hCpd1 hT u.val r m a c).trans (mul_le_mul_of_nonneg_left hsum2 hCpd10)
        _ = (Cpd1 * Nidx) * (η * ‖u‖) := by ring
        _ ≤ Kdiff * (η * ‖u‖) := mul_le_mul_of_nonneg_right hCK2 (mul_nonneg hη_pos.le hu_nn)
        _ = Kdiff * η * ‖u‖ := by ring
  exact ⟨A.norm_Nop_zero_le hT hTd hB1 hCglue0 hη_pos (fun r ↦ hB hT hTd (by simp) r)
      (hCglue hT) hlin_val hK0_le,
    A.norm_Nop_sub_le hT hTd hB1 hCglue0 hCpd20 hKdiff0 hη_pos (fun hw r ↦ hB hT hTd hw r)
      (hCglue hT) (hCpd2 hT) hlin_val hrec_lo hKlip_le⟩

end DeTurckAtlas

end ContractionSection

end TauCeti.Manifold
