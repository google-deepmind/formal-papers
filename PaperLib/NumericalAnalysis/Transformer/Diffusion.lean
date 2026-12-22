module

public import PaperLib.NumericalAnalysis.Transformer.Architecture

/-!
# Pre-Normalization Diffusion Transformer Blocks and Steered Stacks

This module formalizes pre-normalization (Pre-LN) sequence residual sublayers, Diffusion
Transformer blocks (`DiTBlock`) with multi-head self-attention, conditioning-projected multi-head
cross-attention, and feed-forward sublayers, latent/conditioning steering controls (`evalSteered`),
arbitrary-depth stacks (`evalStack`, `evalSteeredStack`), joint `ContDiff ℝ r` smoothness,
feature-wise shift equivariance, and steering-sensitivity witnesses.

## Main declarations

- `NeuralNetwork.preLNResidualSeq`, `NeuralNetwork.preLNResidualSeq_def`,
  `NeuralNetwork.preLNResidualSeq_apply`, `NeuralNetwork.preLNResidualSeq_zero`,
  `NeuralNetwork.preLNResidualSeq_add_const`, `NeuralNetwork.contDiff_preLNResidualSeq`.
- `NeuralNetwork.DiTBlock`, `NeuralNetwork.DiTBlock.selfAttnStep`,
  `NeuralNetwork.DiTBlock.crossAttnStep`, `NeuralNetwork.DiTBlock.mlpStep`,
  `NeuralNetwork.DiTBlock.eval`, `NeuralNetwork.DiTBlock.evalSteered`,
  `NeuralNetwork.DiTBlock.evalSteered_zero`, `NeuralNetwork.DiTBlock.contDiff_selfAttnStep`,
  `NeuralNetwork.DiTBlock.contDiff_crossAttnStep`, `NeuralNetwork.DiTBlock.contDiff_mlpStep`,
  `NeuralNetwork.DiTBlock.contDiff_eval`, `NeuralNetwork.DiTBlock.contDiff_eval_tanh`,
  `NeuralNetwork.DiTBlock.contDiff_evalSteered`, `NeuralNetwork.DiTBlock.contDiff_evalSteered_tanh`.
- `NeuralNetwork.DiTBlock.evalStack`, `NeuralNetwork.DiTBlock.evalStack_nil`,
  `NeuralNetwork.DiTBlock.evalStack_cons`, `NeuralNetwork.DiTBlock.evalStack_append`,
  `NeuralNetwork.DiTBlock.contDiff_evalStack`, `NeuralNetwork.DiTBlock.evalSteeredStack`,
  `NeuralNetwork.DiTBlock.evalSteeredStack_nil`, `NeuralNetwork.DiTBlock.evalSteeredStack_cons`,
  `NeuralNetwork.DiTBlock.evalSteeredStack_zero`,
  `NeuralNetwork.DiTBlock.contDiff_evalSteeredStack`,
  `NeuralNetwork.DiTBlock.contDiff_evalSteeredStack_tanh`, `NeuralNetwork.DiTBlock.eval_add_const`,
  `NeuralNetwork.DiTBlock.evalSteered_add_const`, `NeuralNetwork.DiTBlock.evalStack_add_const`,
  `NeuralNetwork.DiTBlock.evalSteeredStack_add_const`,
  `NeuralNetwork.exists_diTBlock_smooth_and_steering_sensitive`.

## References

* Jihoon Hong, Alice Chan, Qiyue Dai, Julian Skifstad, Glen Chou, *Activation Steering of Video
  Generation Models via Reduced-Order Linear Optimal Control*, arXiv:2606.04775 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace NeuralNetwork

/-! ### Pre-Normalization Residual Sequence Sublayer -/

section PreLNResidual

variable {m d : ℕ}

/-- Sequence-wise Pre-LN residual sublayer `X + sub (fun j ↦ norm.eval eps (X j))`, normalizing
each token row before applying `sub` and adding the residual skip connection. -/
noncomputable def preLNResidualSeq (norm : LayerNormAffine d) (eps : ℝ)
    (sub : (Fin m → Fin d → ℝ) → (Fin m → Fin d → ℝ)) (X : Fin m → Fin d → ℝ) :
    Fin m → Fin d → ℝ :=
  X + sub (fun j ↦ norm.eval eps (X j))

/-- Definitional expansion of `NeuralNetwork.preLNResidualSeq`. -/
lemma preLNResidualSeq_def (norm : LayerNormAffine d) (eps : ℝ)
    (sub : (Fin m → Fin d → ℝ) → (Fin m → Fin d → ℝ)) (X : Fin m → Fin d → ℝ) :
    preLNResidualSeq norm eps sub X = X + sub (fun j ↦ norm.eval eps (X j)) := rfl

/-- Row-wise evaluation of `NeuralNetwork.preLNResidualSeq`. -/
@[simp, grind =]
lemma preLNResidualSeq_apply (norm : LayerNormAffine d) (eps : ℝ)
    (sub : (Fin m → Fin d → ℝ) → (Fin m → Fin d → ℝ)) (X : Fin m → Fin d → ℝ) (i : Fin m) :
    preLNResidualSeq norm eps sub X i = X i + sub (fun j ↦ norm.eval eps (X j)) i := rfl

/-- A Pre-LN residual sublayer with zero operator `sub = 0` reduces to the identity map. -/
@[simp, grind =]
lemma preLNResidualSeq_zero (norm : LayerNormAffine d) (eps : ℝ) (X : Fin m → Fin d → ℝ) :
    preLNResidualSeq norm eps 0 X = X := by simp [preLNResidualSeq_def]

/-- For `0 < d`, adding a feature-wise constant shift `c` to every row of `X` shifts
`preLNResidualSeq norm eps sub X` row-wise by `c`. -/
theorem preLNResidualSeq_add_const (hd : 0 < d) (norm : LayerNormAffine d) (eps : ℝ)
    (sub : (Fin m → Fin d → ℝ) → (Fin m → Fin d → ℝ)) (X : Fin m → Fin d → ℝ) (c : ℝ) :
    preLNResidualSeq norm eps sub (fun i a ↦ X i a + c) =
      fun i a ↦ preLNResidualSeq norm eps sub X i a + c := by
  have hnorm : (fun j ↦ norm.eval eps (fun a ↦ X j a + c)) = fun j ↦ norm.eval eps (X j) :=
    funext fun j ↦ layerNorm_add_const hd eps norm.gain norm.bias (X j) c
  ext i a; simp only [preLNResidualSeq_apply, Pi.add_apply, hnorm]; ring

/-- `preLNResidualSeq norm eps sub` is `ContDiff ℝ r` whenever `0 < eps` and `sub` is
`ContDiff ℝ r`. -/
theorem contDiff_preLNResidualSeq (norm : LayerNormAffine d) {eps : ℝ} (heps : 0 < eps)
    {sub : (Fin m → Fin d → ℝ) → (Fin m → Fin d → ℝ)} {r : WithTop ℕ∞}
    (hsub : ContDiff ℝ r sub) : ContDiff ℝ r (preLNResidualSeq norm eps sub) := by
  have hnorm : ContDiff ℝ r (fun X : Fin m → Fin d → ℝ ↦ fun j ↦ norm.eval eps (X j)) :=
    contDiff_pi.mpr fun j ↦
      (norm.contDiff_eval heps).comp (contDiff_apply ℝ (fun _ : Fin m ↦ Fin d → ℝ) j)
  exact contDiff_id.add (hsub.comp hnorm)

end PreLNResidual

/-! ### Pre-Normalization Diffusion Transformer Block -/

/-- Pre-LN Diffusion Transformer block (`DiTBlock`) combining multi-head self-attention,
conditioning-projected multi-head cross-attention, positionwise feed-forward network, and three
pre-normalization affine layers. -/
@[ext]
structure DiTBlock (h d_model d_text d_k d_v d_ff : ℕ) where
  /-- Multi-head self-attention sublayer on latent token representations. -/
  selfAttn : MultiHeadAttention h d_model d_k d_v
  /-- Multi-head cross-attention sublayer attending to projected conditioning tokens. -/
  crossAttn : MultiHeadAttention h d_model d_k d_v
  /-- Affine projection mapping conditioning tokens from `ℝ^{d_text}` into `ℝ^{d_model}`. -/
  textProj : AffineLayer d_text d_model
  /-- Positionwise feed-forward sublayer. -/
  ffn : FeedForwardSublayer d_model d_ff
  /-- Pre-normalization applied before self-attention. -/
  norm1 : LayerNormAffine d_model
  /-- Pre-normalization applied to queries before cross-attention. -/
  norm2 : LayerNormAffine d_model
  /-- Pre-normalization applied before the feed-forward sublayer. -/
  norm3 : LayerNormAffine d_model

namespace DiTBlock
section

variable {h d_model d_text d_k d_v d_ff : ℕ}

section

variable (B : DiTBlock h d_model d_text d_k d_v d_ff)

/-- Pre-LN self-attention residual sublayer:
`X + B.selfAttn.eval (fullMask m m) (norm1 ∘ X) (norm1 ∘ X)`. -/
noncomputable def selfAttnStep (eps : ℝ) {m : ℕ} (X : Fin m → Fin d_model → ℝ) :
    Fin m → Fin d_model → ℝ :=
  preLNResidualSeq B.norm1 eps (fun Z ↦ B.selfAttn.eval (fullMask m m) Z Z) X

/-- Definitional expansion of `DiTBlock.selfAttnStep`. -/
lemma selfAttnStep_def (eps : ℝ) {m : ℕ} (X : Fin m → Fin d_model → ℝ) :
    B.selfAttnStep eps X = X + B.selfAttn.eval (fullMask m m)
      (fun i ↦ B.norm1.eval eps (X i)) (fun i ↦ B.norm1.eval eps (X i)) := rfl

/-- Express `DiTBlock.selfAttnStep` directly as a `preLNResidualSeq` wrapper. -/
lemma selfAttnStep_eq_preLNResidualSeq (eps : ℝ) {m : ℕ} (X : Fin m → Fin d_model → ℝ) :
    B.selfAttnStep eps X =
      preLNResidualSeq B.norm1 eps (fun Z ↦ B.selfAttn.eval (fullMask m m) Z Z) X := rfl

/-- Row-wise evaluation of `DiTBlock.selfAttnStep`. -/
@[simp, grind =]
lemma selfAttnStep_apply (eps : ℝ) {m : ℕ} (X : Fin m → Fin d_model → ℝ) (i : Fin m) :
    B.selfAttnStep eps X i = X i + B.selfAttn.eval (fullMask m m)
      (fun j ↦ B.norm1.eval eps (X j)) (fun j ↦ B.norm1.eval eps (X j)) i := rfl

/-- `B.selfAttnStep eps` is `ContDiff ℝ r` whenever `0 < eps` and `0 < m`. -/
theorem contDiff_selfAttnStep {m : ℕ} {eps : ℝ} (heps : 0 < eps) (hm : 0 < m)
    {r : WithTop ℕ∞} : ContDiff ℝ r (B.selfAttnStep eps (m := m)) :=
  contDiff_preLNResidualSeq B.norm1 heps
    (B.selfAttn.contDiff_eval_self fun i ↦ fullMask_nonempty hm i)

/-- Pre-LN cross-attention residual sublayer conditioned on projected tokens `textProj ∘ H`:
`X' + B.crossAttn.eval (fullMask m n) (norm2 ∘ X') (textProj ∘ H)`. -/
noncomputable def crossAttnStep (eps : ℝ) {m n : ℕ} (X' : Fin m → Fin d_model → ℝ)
    (H : Fin n → Fin d_text → ℝ) : Fin m → Fin d_model → ℝ :=
  X' + B.crossAttn.eval (fullMask m n)
    (fun i ↦ B.norm2.eval eps (X' i)) (fun j ↦ B.textProj.eval (H j))

/-- Definitional expansion of `DiTBlock.crossAttnStep`. -/
lemma crossAttnStep_def (eps : ℝ) {m n : ℕ} (X' : Fin m → Fin d_model → ℝ)
    (H : Fin n → Fin d_text → ℝ) :
    B.crossAttnStep eps X' H = X' + B.crossAttn.eval (fullMask m n)
      (fun i ↦ B.norm2.eval eps (X' i)) (fun j ↦ B.textProj.eval (H j)) := rfl

/-- Express `DiTBlock.crossAttnStep` at fixed `H` as a `preLNResidualSeq` wrapper. -/
lemma crossAttnStep_eq_preLNResidualSeq (eps : ℝ) {m n : ℕ} (X' : Fin m → Fin d_model → ℝ)
    (H : Fin n → Fin d_text → ℝ) :
    B.crossAttnStep eps X' H = preLNResidualSeq B.norm2 eps
      (fun Z ↦ B.crossAttn.eval (fullMask m n) Z (fun j ↦ B.textProj.eval (H j))) X' := rfl

/-- Row-wise evaluation of `DiTBlock.crossAttnStep`. -/
@[simp, grind =]
lemma crossAttnStep_apply (eps : ℝ) {m n : ℕ} (X' : Fin m → Fin d_model → ℝ)
    (H : Fin n → Fin d_text → ℝ) (i : Fin m) :
    B.crossAttnStep eps X' H i = X' i + B.crossAttn.eval (fullMask m n)
      (fun j ↦ B.norm2.eval eps (X' j)) (fun j ↦ B.textProj.eval (H j)) i := rfl

/-- Row `i` of `DiTBlock.crossAttnStep` depends on `X'` solely through row `X' i`. -/
theorem crossAttnStep_row_congr (eps : ℝ) {m n : ℕ} {X'₁ X'₂ : Fin m → Fin d_model → ℝ}
    (H : Fin n → Fin d_text → ℝ) {i : Fin m} (hX : X'₁ i = X'₂ i) :
    B.crossAttnStep eps X'₁ H i = B.crossAttnStep eps X'₂ H i := by
  rw [crossAttnStep_apply, crossAttnStep_apply, hX]
  congr 1
  exact B.crossAttn.eval_congr (congrArg (B.norm2.eval eps) hX) (fun _ _ ↦ rfl)

/-- `B.crossAttnStep eps` is `ContDiff ℝ r` jointly in `(X', H)` whenever `0 < eps` and
`0 < n`. -/
theorem contDiff_crossAttnStep {m n : ℕ} {eps : ℝ} (heps : 0 < eps) (hn : 0 < n)
    {r : WithTop ℕ∞} :
    ContDiff ℝ r (fun p : (Fin m → Fin d_model → ℝ) × (Fin n → Fin d_text → ℝ) ↦
      B.crossAttnStep eps p.1 p.2) := by
  let Q := (Fin m → Fin d_model → ℝ) × (Fin n → Fin d_text → ℝ)
  have hnorm : ContDiff ℝ r (fun p : Q ↦ fun i ↦ B.norm2.eval eps (p.1 i)) :=
    contDiff_pi.mpr fun i ↦ (B.norm2.contDiff_eval heps).comp
      ((contDiff_apply ℝ (fun _ : Fin m ↦ Fin d_model → ℝ) i).comp contDiff_fst)
  have htext : ContDiff ℝ r (fun p : Q ↦ fun j ↦ B.textProj.eval (p.2 j)) :=
    contDiff_pi.mpr fun j ↦ B.textProj.contDiff_eval.comp
      ((contDiff_apply ℝ (fun _ : Fin n ↦ Fin d_text → ℝ) j).comp contDiff_snd)
  have hcross : ContDiff ℝ r (fun p : Q ↦ B.crossAttn.eval (fullMask m n)
      (fun i ↦ B.norm2.eval eps (p.1 i)) (fun j ↦ B.textProj.eval (p.2 j))) :=
    (B.crossAttn.contDiff_eval fun i ↦ fullMask_nonempty hn i).comp
      (f := fun p : Q ↦ (fun i ↦ B.norm2.eval eps (p.1 i), fun j ↦ B.textProj.eval (p.2 j)))
      (hnorm.prodMk htext)
  exact contDiff_fst.add hcross

/-- Pre-LN feed-forward residual sublayer `Xattn + B.ffn.evalSeq act (norm3 ∘ Xattn)`. -/
noncomputable def mlpStep (act : ℝ → ℝ) (eps : ℝ) {m : ℕ}
    (Xattn : Fin m → Fin d_model → ℝ) : Fin m → Fin d_model → ℝ :=
  preLNResidualSeq B.norm3 eps (B.ffn.evalSeq act) Xattn

/-- Definitional expansion of `DiTBlock.mlpStep`. -/
lemma mlpStep_def (act : ℝ → ℝ) (eps : ℝ) {m : ℕ} (Xattn : Fin m → Fin d_model → ℝ) :
    B.mlpStep act eps Xattn =
      Xattn + B.ffn.evalSeq act (fun i ↦ B.norm3.eval eps (Xattn i)) := rfl

/-- Express `DiTBlock.mlpStep` directly as a `preLNResidualSeq` wrapper. -/
lemma mlpStep_eq_preLNResidualSeq (act : ℝ → ℝ) (eps : ℝ) {m : ℕ}
    (Xattn : Fin m → Fin d_model → ℝ) :
    B.mlpStep act eps Xattn = preLNResidualSeq B.norm3 eps (B.ffn.evalSeq act) Xattn := rfl

/-- Row-wise evaluation of `DiTBlock.mlpStep`. -/
@[simp, grind =]
lemma mlpStep_apply (act : ℝ → ℝ) (eps : ℝ) {m : ℕ} (Xattn : Fin m → Fin d_model → ℝ)
    (i : Fin m) :
    B.mlpStep act eps Xattn i = Xattn i + B.ffn.eval act (B.norm3.eval eps (Xattn i)) := rfl

/-- `B.mlpStep act eps` is `ContDiff ℝ r` whenever `act` is `ContDiff ℝ r` and `0 < eps`. -/
theorem contDiff_mlpStep {m : ℕ} {act : ℝ → ℝ} {r : WithTop ℕ∞} (ha : ContDiff ℝ r act)
    {eps : ℝ} (heps : 0 < eps) : ContDiff ℝ r (B.mlpStep act eps (m := m)) :=
  contDiff_preLNResidualSeq B.norm3 heps (B.ffn.contDiff_evalSeq ha)

/-- Unsteered forward evaluation of a `DiTBlock` on conditioning sequence `H` and latent sequence
`X`: self-attention step, followed by cross-attention conditioned on `H`, followed by MLP step. -/
noncomputable def eval (act : ℝ → ℝ) (eps : ℝ) {m n : ℕ}
    (H : Fin n → Fin d_text → ℝ) (X : Fin m → Fin d_model → ℝ) : Fin m → Fin d_model → ℝ :=
  let X' := B.selfAttnStep eps X
  let Xattn := B.crossAttnStep eps X' H
  B.mlpStep act eps Xattn

/-- Definitional expansion of `DiTBlock.eval`. -/
lemma eval_def (act : ℝ → ℝ) (eps : ℝ) {m n : ℕ}
    (H : Fin n → Fin d_text → ℝ) (X : Fin m → Fin d_model → ℝ) :
    B.eval act eps H X = B.mlpStep act eps (B.crossAttnStep eps (B.selfAttnStep eps X) H) := rfl

/-- Row-wise evaluation of `DiTBlock.eval`. -/
@[simp, grind =]
lemma eval_apply (act : ℝ → ℝ) (eps : ℝ) {m n : ℕ}
    (H : Fin n → Fin d_text → ℝ) (X : Fin m → Fin d_model → ℝ) (i : Fin m) :
    B.eval act eps H X i =
      B.mlpStep act eps (B.crossAttnStep eps (B.selfAttnStep eps X) H) i := rfl

/-- `B.eval act eps` is `ContDiff ℝ r` jointly in `(H, X)` whenever `act` is `ContDiff ℝ r`,
`0 < eps`, `0 < m`, and `0 < n`. -/
theorem contDiff_eval {m n : ℕ} {act : ℝ → ℝ} {r : WithTop ℕ∞} (ha : ContDiff ℝ r act)
    {eps : ℝ} (heps : 0 < eps) (hm : 0 < m) (hn : 0 < n) :
    ContDiff ℝ r (fun p : (Fin n → Fin d_text → ℝ) × (Fin m → Fin d_model → ℝ) ↦
      B.eval act eps p.1 p.2) := by
  let Q := (Fin n → Fin d_text → ℝ) × (Fin m → Fin d_model → ℝ)
  have h1 : ContDiff ℝ r (fun p : Q ↦ B.selfAttnStep eps p.2) :=
    (B.contDiff_selfAttnStep heps hm).comp contDiff_snd
  have h2 : ContDiff ℝ r (fun p : Q ↦ B.crossAttnStep eps (B.selfAttnStep eps p.2) p.1) :=
    (B.contDiff_crossAttnStep heps hn).comp
      (f := fun p : Q ↦ (B.selfAttnStep eps p.2, p.1)) (h1.prodMk contDiff_fst)
  exact (B.contDiff_mlpStep ha heps).comp h2

/-- Smooth (`ContDiff ℝ ⊤`) specialization of `DiTBlock.contDiff_eval` for `Real.tanh`. -/
theorem contDiff_eval_tanh {m n : ℕ} {eps : ℝ} (heps : 0 < eps) (hm : 0 < m) (hn : 0 < n) :
    ContDiff ℝ ⊤ (fun p : (Fin n → Fin d_text → ℝ) × (Fin m → Fin d_model → ℝ) ↦
      B.eval Real.tanh eps p.1 p.2) :=
  B.contDiff_eval contDiff_tanh heps hm hn

/-- Steered forward evaluation of a `DiTBlock` with conditioning-space control `u_h` and output
residual control `u_v`: `B.eval act eps (H + u_h) X + u_v`. -/
noncomputable def evalSteered (act : ℝ → ℝ) (eps : ℝ) {m n : ℕ}
    (H : Fin n → Fin d_text → ℝ) (X : Fin m → Fin d_model → ℝ)
    (u_h : Fin n → Fin d_text → ℝ) (u_v : Fin m → Fin d_model → ℝ) :
    Fin m → Fin d_model → ℝ :=
  B.eval act eps (H + u_h) X + u_v

/-- Definitional expansion of `DiTBlock.evalSteered`. -/
lemma evalSteered_def (act : ℝ → ℝ) (eps : ℝ) {m n : ℕ} (H : Fin n → Fin d_text → ℝ)
    (X : Fin m → Fin d_model → ℝ) (u_h : Fin n → Fin d_text → ℝ)
    (u_v : Fin m → Fin d_model → ℝ) :
    B.evalSteered act eps H X u_h u_v = B.eval act eps (H + u_h) X + u_v := rfl

/-- Explicit sub-step expansion of `DiTBlock.evalSteered`. -/
lemma evalSteered_eq_steps (act : ℝ → ℝ) (eps : ℝ) {m n : ℕ} (H : Fin n → Fin d_text → ℝ)
    (X : Fin m → Fin d_model → ℝ) (u_h : Fin n → Fin d_text → ℝ)
    (u_v : Fin m → Fin d_model → ℝ) :
    B.evalSteered act eps H X u_h u_v =
      B.mlpStep act eps (B.crossAttnStep eps (B.selfAttnStep eps X) (H + u_h)) + u_v := rfl

/-- Row-wise evaluation of `DiTBlock.evalSteered`. -/
@[simp, grind =]
lemma evalSteered_apply (act : ℝ → ℝ) (eps : ℝ) {m n : ℕ} (H : Fin n → Fin d_text → ℝ)
    (X : Fin m → Fin d_model → ℝ) (u_h : Fin n → Fin d_text → ℝ)
    (u_v : Fin m → Fin d_model → ℝ) (i : Fin m) :
    B.evalSteered act eps H X u_h u_v i = B.eval act eps (H + u_h) X i + u_v i := rfl

/-- Setting both steering controls `(u_h, u_v)` to zero recovers unsteered `B.eval`. -/
theorem evalSteered_zero (act : ℝ → ℝ) (eps : ℝ) {m n : ℕ}
    (H : Fin n → Fin d_text → ℝ) (X : Fin m → Fin d_model → ℝ) :
    B.evalSteered act eps H X 0 0 = B.eval act eps H X := by simp [evalSteered_def]

/-- Setting conditioning control `u_h = 0` yields `B.eval act eps H X + u_v`. -/
@[simp, grind =]
lemma evalSteered_zero_left (act : ℝ → ℝ) (eps : ℝ) {m n : ℕ} (H : Fin n → Fin d_text → ℝ)
    (X : Fin m → Fin d_model → ℝ) (u_v : Fin m → Fin d_model → ℝ) :
    B.evalSteered act eps H X 0 u_v = B.eval act eps H X + u_v := by simp [evalSteered_def]

/-- Setting output residual control `u_v = 0` yields `B.eval act eps (H + u_h) X`. -/
@[simp, grind =]
lemma evalSteered_zero_right (act : ℝ → ℝ) (eps : ℝ) {m n : ℕ} (H : Fin n → Fin d_text → ℝ)
    (X : Fin m → Fin d_model → ℝ) (u_h : Fin n → Fin d_text → ℝ) :
    B.evalSteered act eps H X u_h 0 = B.eval act eps (H + u_h) X := by simp [evalSteered_def]

/-- `B.evalSteered act eps` is `ContDiff ℝ r` jointly in `(H, X, u_h, u_v)` whenever `act` is
`ContDiff ℝ r`, `0 < eps`, `0 < m`, and `0 < n`. -/
theorem contDiff_evalSteered {m n : ℕ} {act : ℝ → ℝ} {r : WithTop ℕ∞} (ha : ContDiff ℝ r act)
    {eps : ℝ} (heps : 0 < eps) (hm : 0 < m) (hn : 0 < n) :
    ContDiff ℝ r (fun p : (Fin n → Fin d_text → ℝ) × (Fin m → Fin d_model → ℝ) ×
        (Fin n → Fin d_text → ℝ) × (Fin m → Fin d_model → ℝ) ↦
      B.evalSteered act eps p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let P := (Fin n → Fin d_text → ℝ) × (Fin m → Fin d_model → ℝ) ×
    (Fin n → Fin d_text → ℝ) × (Fin m → Fin d_model → ℝ)
  have hH : ContDiff ℝ r (fun p : P ↦ p.1 + p.2.2.1) :=
    contDiff_fst.add (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
  exact ((B.contDiff_eval ha heps hm hn).comp
    (f := fun p : P ↦ (p.1 + p.2.2.1, p.2.1))
    (hH.prodMk (contDiff_fst.comp contDiff_snd))).add
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))

/-- Smooth (`ContDiff ℝ ⊤`) specialization of `DiTBlock.contDiff_evalSteered` for `Real.tanh`. -/
theorem contDiff_evalSteered_tanh {m n : ℕ} {eps : ℝ} (heps : 0 < eps) (hm : 0 < m) (hn : 0 < n) :
    ContDiff ℝ ⊤ (fun p : (Fin n → Fin d_text → ℝ) × (Fin m → Fin d_model → ℝ) ×
        (Fin n → Fin d_text → ℝ) × (Fin m → Fin d_model → ℝ) ↦
      B.evalSteered Real.tanh eps p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  B.contDiff_evalSteered contDiff_tanh heps hm hn

/-! #### Feature-Wise Constant-Shift Equivariance -/

/-- For `0 < d_model`, shifting every latent row of `X` by a feature-wise constant `c` shifts
`B.selfAttnStep eps X` by `c`. -/
theorem selfAttnStep_add_const (hd : 0 < d_model) (eps : ℝ) {m : ℕ}
    (X : Fin m → Fin d_model → ℝ) (c : ℝ) :
    B.selfAttnStep eps (fun i a ↦ X i a + c) = fun i a ↦ B.selfAttnStep eps X i a + c :=
  preLNResidualSeq_add_const hd B.norm1 eps _ X c

/-- For `0 < d_model`, shifting every query row of `X'` by a feature-wise constant `c` shifts
`B.crossAttnStep eps X' H` by `c`. -/
theorem crossAttnStep_add_const (hd : 0 < d_model) (eps : ℝ) {m n : ℕ}
    (X' : Fin m → Fin d_model → ℝ) (H : Fin n → Fin d_text → ℝ) (c : ℝ) :
    B.crossAttnStep eps (fun i a ↦ X' i a + c) H =
      fun i a ↦ B.crossAttnStep eps X' H i a + c :=
  preLNResidualSeq_add_const hd B.norm2 eps
    (fun Z ↦ B.crossAttn.eval (fullMask m n) Z (fun j ↦ B.textProj.eval (H j))) X' c

/-- For `0 < d_model`, shifting every latent row of `Xattn` by a feature-wise constant `c` shifts
`B.mlpStep act eps Xattn` by `c`. -/
theorem mlpStep_add_const (hd : 0 < d_model) (act : ℝ → ℝ) (eps : ℝ) {m : ℕ}
    (Xattn : Fin m → Fin d_model → ℝ) (c : ℝ) :
    B.mlpStep act eps (fun i a ↦ Xattn i a + c) =
      fun i a ↦ B.mlpStep act eps Xattn i a + c :=
  preLNResidualSeq_add_const hd B.norm3 eps (B.ffn.evalSeq act) Xattn c

/-- For `0 < d_model`, shifting every latent row of `X` by a feature-wise constant `c` shifts the
full Pre-LN block output `B.eval act eps H X` by `c`. -/
theorem eval_add_const (hd : 0 < d_model) (act : ℝ → ℝ) (eps : ℝ) {m n : ℕ}
    (H : Fin n → Fin d_text → ℝ) (X : Fin m → Fin d_model → ℝ) (c : ℝ) :
    B.eval act eps H (fun i a ↦ X i a + c) = fun i a ↦ B.eval act eps H X i a + c := by
  rw [eval_def, B.selfAttnStep_add_const hd eps X c, B.crossAttnStep_add_const hd eps _ H c,
    B.mlpStep_add_const hd act eps _ c, eval_def]

/-- For `0 < d_model`, shifting every latent row of `X` by a feature-wise constant `c` shifts the
steered block output `B.evalSteered act eps H X u_h u_v` by `c`. -/
theorem evalSteered_add_const (hd : 0 < d_model) (act : ℝ → ℝ) (eps : ℝ) {m n : ℕ}
    (H : Fin n → Fin d_text → ℝ) (X : Fin m → Fin d_model → ℝ)
    (u_h : Fin n → Fin d_text → ℝ) (u_v : Fin m → Fin d_model → ℝ) (c : ℝ) :
    B.evalSteered act eps H (fun i a ↦ X i a + c) u_h u_v =
      fun i a ↦ B.evalSteered act eps H X u_h u_v i a + c := by
  ext i a
  simp only [evalSteered_apply, Pi.add_apply, B.eval_add_const hd act eps (H + u_h) X c]
  ring

end

/-! ### Stacks of Pre-LN Diffusion Transformer Blocks -/

/-- Sequentially compose a list of `DiTBlock` modules conditioned on `H`. -/
noncomputable def evalStack :
    List (DiTBlock h d_model d_text d_k d_v d_ff) → (ℝ → ℝ) → ℝ →
      {m n : ℕ} → (Fin n → Fin d_text → ℝ) → (Fin m → Fin d_model → ℝ) →
      Fin m → Fin d_model → ℝ
  | [], _, _, _, _, _, X => X
  | B :: rest, act, eps, _, _, H, X => evalStack rest act eps H (B.eval act eps H X)

/-- Empty-stack base case for `DiTBlock.evalStack`. -/
@[simp, grind =]
lemma evalStack_nil (act : ℝ → ℝ) (eps : ℝ) {m n : ℕ}
    (H : Fin n → Fin d_text → ℝ) (X : Fin m → Fin d_model → ℝ) :
    evalStack ([] : List (DiTBlock h d_model d_text d_k d_v d_ff)) act eps H X = X := rfl

/-- Head-cons recursion step for `DiTBlock.evalStack`. -/
@[simp, grind =]
lemma evalStack_cons (B : DiTBlock h d_model d_text d_k d_v d_ff)
    (rest : List (DiTBlock h d_model d_text d_k d_v d_ff)) (act : ℝ → ℝ) (eps : ℝ)
    {m n : ℕ} (H : Fin n → Fin d_text → ℝ) (X : Fin m → Fin d_model → ℝ) :
    evalStack (B :: rest) act eps H X = evalStack rest act eps H (B.eval act eps H X) := rfl

/-- Single-block stack evaluation coincides with `B.eval`. -/
@[simp, grind =]
lemma evalStack_singleton (B : DiTBlock h d_model d_text d_k d_v d_ff) (act : ℝ → ℝ) (eps : ℝ)
    {m n : ℕ} (H : Fin n → Fin d_text → ℝ) (X : Fin m → Fin d_model → ℝ) :
    evalStack [B] act eps H X = B.eval act eps H X := rfl

/-- Evaluating a concatenated `DiTBlock` stack equals sequential evaluation of its halves. -/
theorem evalStack_append (l₁ l₂ : List (DiTBlock h d_model d_text d_k d_v d_ff))
    (act : ℝ → ℝ) (eps : ℝ) {m n : ℕ}
    (H : Fin n → Fin d_text → ℝ) (X : Fin m → Fin d_model → ℝ) :
    evalStack (l₁ ++ l₂) act eps H X = evalStack l₂ act eps H (evalStack l₁ act eps H X) := by
  induction l₁ generalizing X with
  | nil => rfl
  | cons B rest ih => exact ih (B.eval act eps H X)

/-- `evalStack blocks act eps` is `ContDiff ℝ r` jointly in `(H, X)` whenever `act` is
`ContDiff ℝ r`, `0 < eps`, `0 < m`, and `0 < n`. -/
theorem contDiff_evalStack (blocks : List (DiTBlock h d_model d_text d_k d_v d_ff))
    {m n : ℕ} {act : ℝ → ℝ} {r : WithTop ℕ∞} (ha : ContDiff ℝ r act)
    {eps : ℝ} (heps : 0 < eps) (hm : 0 < m) (hn : 0 < n) :
    ContDiff ℝ r (fun p : (Fin n → Fin d_text → ℝ) × (Fin m → Fin d_model → ℝ) ↦
      evalStack blocks act eps p.1 p.2) := by
  induction blocks with
  | nil => exact contDiff_snd
  | cons B rest ih => exact ih.comp (contDiff_fst.prodMk (B.contDiff_eval ha heps hm hn))

/-- Smooth (`ContDiff ℝ ⊤`) specialization of `DiTBlock.contDiff_evalStack` for `Real.tanh`. -/
theorem contDiff_evalStack_tanh (blocks : List (DiTBlock h d_model d_text d_k d_v d_ff))
    {m n : ℕ} {eps : ℝ} (heps : 0 < eps) (hm : 0 < m) (hn : 0 < n) :
    ContDiff ℝ ⊤ (fun p : (Fin n → Fin d_text → ℝ) × (Fin m → Fin d_model → ℝ) ↦
      evalStack blocks Real.tanh eps p.1 p.2) :=
  contDiff_evalStack blocks contDiff_tanh heps hm hn

/-- Feature-wise constant-shift equivariance of `DiTBlock.evalStack` when `0 < d_model`. -/
theorem evalStack_add_const (hd : 0 < d_model)
    (blocks : List (DiTBlock h d_model d_text d_k d_v d_ff)) (act : ℝ → ℝ) (eps : ℝ)
    {m n : ℕ} (H : Fin n → Fin d_text → ℝ) (X : Fin m → Fin d_model → ℝ) (c : ℝ) :
    evalStack blocks act eps H (fun i a ↦ X i a + c) =
      fun i a ↦ evalStack blocks act eps H X i a + c := by
  induction blocks generalizing X with
  | nil => rfl
  | cons B rest ih =>
    rw [evalStack_cons, evalStack_cons, B.eval_add_const hd act eps H X c]
    exact ih (B.eval act eps H X)

/-- Sequentially compose a list of `DiTBlock` modules with per-layer conditioning controls
`u_h : Fin blocks.length → Fin n → Fin d_text → ℝ` and residual output controls
`u_v : Fin blocks.length → Fin m → Fin d_model → ℝ`. -/
noncomputable def evalSteeredStack :
    (blocks : List (DiTBlock h d_model d_text d_k d_v d_ff)) → (ℝ → ℝ) → ℝ →
      {m n : ℕ} → (Fin n → Fin d_text → ℝ) → (Fin m → Fin d_model → ℝ) →
      (Fin blocks.length → Fin n → Fin d_text → ℝ) →
      (Fin blocks.length → Fin m → Fin d_model → ℝ) → Fin m → Fin d_model → ℝ
  | [], _, _, _, _, _, X, _, _ => X
  | B :: rest, act, eps, _, _, H, X, uh, uv =>
    evalSteeredStack rest act eps H (B.evalSteered act eps H X (uh 0) (uv 0))
      (fun k ↦ uh k.succ) (fun k ↦ uv k.succ)

/-- Empty-stack base case for `DiTBlock.evalSteeredStack`. -/
@[simp, grind =]
lemma evalSteeredStack_nil (act : ℝ → ℝ) (eps : ℝ) {m n : ℕ} (H : Fin n → Fin d_text → ℝ)
    (X : Fin m → Fin d_model → ℝ) (uh : Fin 0 → Fin n → Fin d_text → ℝ)
    (uv : Fin 0 → Fin m → Fin d_model → ℝ) :
    evalSteeredStack ([] : List (DiTBlock h d_model d_text d_k d_v d_ff))
      act eps H X uh uv = X := rfl

/-- Head-cons recursion step for `DiTBlock.evalSteeredStack`. -/
@[simp, grind =]
lemma evalSteeredStack_cons (B : DiTBlock h d_model d_text d_k d_v d_ff)
    (rest : List (DiTBlock h d_model d_text d_k d_v d_ff)) (act : ℝ → ℝ) (eps : ℝ)
    {m n : ℕ} (H : Fin n → Fin d_text → ℝ) (X : Fin m → Fin d_model → ℝ)
    (uh : Fin (B :: rest).length → Fin n → Fin d_text → ℝ)
    (uv : Fin (B :: rest).length → Fin m → Fin d_model → ℝ) :
    evalSteeredStack (B :: rest) act eps H X uh uv =
      evalSteeredStack rest act eps H (B.evalSteered act eps H X (uh 0) (uv 0))
        (fun k ↦ uh k.succ) (fun k ↦ uv k.succ) := rfl

/-- Single-block steered stack evaluation coincides with `B.evalSteered`. -/
@[simp, grind =]
lemma evalSteeredStack_singleton (B : DiTBlock h d_model d_text d_k d_v d_ff) (act : ℝ → ℝ)
    (eps : ℝ) {m n : ℕ} (H : Fin n → Fin d_text → ℝ) (X : Fin m → Fin d_model → ℝ)
    (uh : Fin 1 → Fin n → Fin d_text → ℝ) (uv : Fin 1 → Fin m → Fin d_model → ℝ) :
    evalSteeredStack [B] act eps H X uh uv = B.evalSteered act eps H X (uh 0) (uv 0) := rfl

/-- Zero per-layer steering controls recover unsteered `DiTBlock.evalStack`. -/
@[simp, grind =]
theorem evalSteeredStack_zero (blocks : List (DiTBlock h d_model d_text d_k d_v d_ff))
    (act : ℝ → ℝ) (eps : ℝ) {m n : ℕ}
    (H : Fin n → Fin d_text → ℝ) (X : Fin m → Fin d_model → ℝ) :
    evalSteeredStack blocks act eps H X 0 0 = evalStack blocks act eps H X := by
  induction blocks generalizing X with
  | nil => rfl
  | cons B rest ih =>
    rw [evalSteeredStack_cons, evalStack_cons]
    change evalSteeredStack rest act eps H (B.evalSteered act eps H X 0 0) 0 0 = _
    rw [B.evalSteered_zero]
    exact ih (B.eval act eps H X)

/-- `evalSteeredStack blocks act eps` is `ContDiff ℝ r` jointly in `(H, X, u_h, u_v)` whenever
`act` is `ContDiff ℝ r`, `0 < eps`, `0 < m`, and `0 < n`. -/
theorem contDiff_evalSteeredStack (blocks : List (DiTBlock h d_model d_text d_k d_v d_ff))
    {m n : ℕ} {act : ℝ → ℝ} {r : WithTop ℕ∞} (ha : ContDiff ℝ r act)
    {eps : ℝ} (heps : 0 < eps) (hm : 0 < m) (hn : 0 < n) :
    ContDiff ℝ r
      (fun p : (Fin n → Fin d_text → ℝ) × (Fin m → Fin d_model → ℝ) ×
          (Fin blocks.length → Fin n → Fin d_text → ℝ) ×
          (Fin blocks.length → Fin m → Fin d_model → ℝ) ↦
        evalSteeredStack blocks act eps p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  induction blocks with
  | nil => exact contDiff_fst.comp contDiff_snd
  | cons B rest ih =>
    let P := (Fin n → Fin d_text → ℝ) × (Fin m → Fin d_model → ℝ) ×
      (Fin (B :: rest).length → Fin n → Fin d_text → ℝ) ×
      (Fin (B :: rest).length → Fin m → Fin d_model → ℝ)
    have huh : ContDiff ℝ r (fun p : P ↦ p.2.2.1) :=
      contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
    have huv : ContDiff ℝ r (fun p : P ↦ p.2.2.2) :=
      contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
    have huh0 : ContDiff ℝ r (fun p : P ↦ p.2.2.1 0) :=
      (contDiff_apply ℝ (fun _ : Fin (B :: rest).length ↦ Fin n → Fin d_text → ℝ) 0).comp huh
    have huv0 : ContDiff ℝ r (fun p : P ↦ p.2.2.2 0) :=
      (contDiff_apply ℝ (fun _ : Fin (B :: rest).length ↦ Fin m → Fin d_model → ℝ) 0).comp huv
    have hstep : ContDiff ℝ r
        (fun p : P ↦ B.evalSteered act eps p.1 p.2.1 (p.2.2.1 0) (p.2.2.2 0)) :=
      (B.contDiff_evalSteered ha heps hm hn).comp
        (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk (huh0.prodMk huv0)))
    have huhs : ContDiff ℝ r (fun p : P ↦ fun k : Fin rest.length ↦ p.2.2.1 k.succ) :=
      contDiff_pi.mpr fun k ↦ (contDiff_apply ℝ
        (fun _ : Fin (B :: rest).length ↦ Fin n → Fin d_text → ℝ) k.succ).comp huh
    have huvs : ContDiff ℝ r (fun p : P ↦ fun k : Fin rest.length ↦ p.2.2.2 k.succ) :=
      contDiff_pi.mpr fun k ↦ (contDiff_apply ℝ
        (fun _ : Fin (B :: rest).length ↦ Fin m → Fin d_model → ℝ) k.succ).comp huv
    exact ih.comp (contDiff_fst.prodMk (hstep.prodMk (huhs.prodMk huvs)))

/-- Smooth (`ContDiff ℝ ⊤`) specialization of `DiTBlock.contDiff_evalSteeredStack` (`Real.tanh`). -/
theorem contDiff_evalSteeredStack_tanh (blocks : List (DiTBlock h d_model d_text d_k d_v d_ff))
    {m n : ℕ} {eps : ℝ} (heps : 0 < eps) (hm : 0 < m) (hn : 0 < n) :
    ContDiff ℝ ⊤ (fun p : (Fin n → Fin d_text → ℝ) × (Fin m → Fin d_model → ℝ) ×
        (Fin blocks.length → Fin n → Fin d_text → ℝ) ×
        (Fin blocks.length → Fin m → Fin d_model → ℝ) ↦
      evalSteeredStack blocks Real.tanh eps p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  contDiff_evalSteeredStack blocks contDiff_tanh heps hm hn

/-- Feature-wise constant-shift equivariance of `DiTBlock.evalSteeredStack` (`0 < d_model`). -/
theorem evalSteeredStack_add_const (hd : 0 < d_model)
    (blocks : List (DiTBlock h d_model d_text d_k d_v d_ff)) (act : ℝ → ℝ) (eps : ℝ)
    {m n : ℕ} (H : Fin n → Fin d_text → ℝ) (X : Fin m → Fin d_model → ℝ)
    (uh : Fin blocks.length → Fin n → Fin d_text → ℝ)
    (uv : Fin blocks.length → Fin m → Fin d_model → ℝ) (c : ℝ) :
    evalSteeredStack blocks act eps H (fun i a ↦ X i a + c) uh uv =
      fun i a ↦ evalSteeredStack blocks act eps H X uh uv i a + c := by
  induction blocks generalizing X with
  | nil => rfl
  | cons B rest ih =>
    rw [evalSteeredStack_cons, evalSteeredStack_cons,
      B.evalSteered_add_const hd act eps H X (uh 0) (uv 0) c]
    exact ih (B.evalSteered act eps H X (uh 0) (uv 0)) (fun k ↦ uh k.succ) (fun k ↦ uv k.succ)

end
end DiTBlock

/-! ### Non-Vacuity and Steering-Sensitivity Witness -/

section Witnesses

private def ditIdLayer : AffineLayer 2 2 := ⟨1, 0⟩

private def ditScaleLayer (c : ℝ) : AffineLayer 2 2 := ⟨c • 1, 0⟩

private def ditShiftLayer : AffineLayer 2 2 := ⟨(2 : ℝ) • 1, fun i ↦ if i = 0 then 1 else -1⟩

private def ditOutLayer : AffineLayer (1 * 2) 2 :=
  ⟨Matrix.of fun i r ↦ if i.val = r.val then 1 else 0, 0⟩

private def ditHead : AttentionHead 2 2 2 := ⟨ditScaleLayer 2, ditShiftLayer, ditIdLayer⟩

private def ditMHA : MultiHeadAttention 1 2 2 2 := ⟨fun _ ↦ ditHead, ditOutLayer⟩

private def ditFFN : FeedForwardSublayer 2 2 := ⟨ditShiftLayer, ditIdLayer⟩

private def ditNorm1 : LayerNormAffine 2 := ⟨fun _ ↦ 2, 0⟩

private def ditNorm2 : LayerNormAffine 2 := ⟨fun _ ↦ 1, 0⟩

private def ditNorm3 : LayerNormAffine 2 := ⟨fun _ ↦ 1, fun i ↦ if i = 0 then 1 else -1⟩

private def ditWitnessBlock : DiTBlock 1 2 2 2 2 2 where
  selfAttn := ditMHA; crossAttn := ditMHA; textProj := ditScaleLayer 2
  ffn := ditFFN; norm1 := ditNorm1; norm2 := ditNorm2; norm3 := ditNorm3

private def ditWitnessH : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0

private def ditWitnessX : Fin 2 → Fin 2 → ℝ := fun i _ ↦ if i = 0 then 1 else 2

private def ditWitnessUh : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1

private def ditWitnessUv : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1

private lemma ditOut_eval (v : Fin (1 * 2) → ℝ) (a : Fin 2) :
    ditOutLayer.eval v a = v ⟨a.val, by omega⟩ := by
  rw [AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  by_cases ha : a = 0
  · subst ha; simp [ditOutLayer]
  · have ha1 : a = 1 := Fin.ext (by omega); subst ha1; simp [ditOutLayer]

private lemma ditMHA_const_val (Xq : Fin 2 → Fin 2 → ℝ) (c : ℝ) (i a : Fin 2) :
    ditMHA.eval (fullMask 2 2) Xq (fun _ _ ↦ c) i a = c := by
  have hhead : ditHead.eval (fullMask 2 2) Xq (fun _ _ ↦ c) i a = c := by
    rw [AttentionHead.eval_apply, scaledDotProductAttention_apply]
    have hwv : ∀ j : Fin 2, ditHead.wv.eval (fun _ : Fin 2 ↦ c) a = c := fun _ ↦ by
      fin_cases a <;> simp [ditHead, ditIdLayer, AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_congr rfl fun j _ ↦ by rw [hwv j], ← Finset.sum_mul,
      sum_attentionWeights_eq_one _ _ (fullMask_nonempty (by norm_num) i), one_mul]
  rw [MultiHeadAttention.eval_apply]
  change ditOutLayer.eval (ditMHA.concatHeads (fullMask 2 2) Xq (fun _ _ ↦ c) i) a = c
  rw [ditOut_eval, MultiHeadAttention.concatHeads_apply]
  have hsymm : finProdFinEquiv.symm (⟨a.val, by omega⟩ : Fin (1 * 2)) = (0, a) := by
    by_cases ha : a = 0
    · subst ha; decide
    · have ha1 : a = 1 := Fin.ext (by omega); subst ha1; decide
  rw [hsymm]; exact hhead

private lemma ditNorm_const (L : LayerNormAffine 2) (c : ℝ) : L.eval 1 (fun _ ↦ c) = L.bias := by
  ext a; rw [LayerNormAffine.eval_apply, layerNorm_apply, coordMean_const (by norm_num)]; ring

/-- Nontrivial witness (`h = 1, d_model = d_text = d_k = d_v = d_ff = 2`, `m = 2, n = 2`,
`Real.tanh`, `eps = 1`): `ditWitnessBlock.evalSteered` is `ContDiff ℝ ⊤`, agrees with unsteered
`eval` at zero controls, and exhibits strict sensitivity to both nonzero `u_v` and nonzero
`u_h`. -/
theorem exists_diTBlock_smooth_and_steering_sensitive :
    ∃ (B : DiTBlock 1 2 2 2 2 2) (H X u_h u_v : Fin 2 → Fin 2 → ℝ),
      u_h ≠ 0 ∧ u_v ≠ 0 ∧
      ContDiff ℝ ⊤ (fun p : (Fin 2 → Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ) ×
          (Fin 2 → Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ) ↦
        B.evalSteered Real.tanh 1 p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      B.evalSteered Real.tanh 1 H X 0 0 = B.eval Real.tanh 1 H X ∧
      B.evalSteered Real.tanh 1 H X 0 u_v ≠ B.eval Real.tanh 1 H X ∧
      B.evalSteered Real.tanh 1 H X u_h 0 ≠ B.eval Real.tanh 1 H X := by
  refine ⟨ditWitnessBlock, ditWitnessH, ditWitnessX, ditWitnessUh, ditWitnessUv,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have h00 := congrFun (congrFun h 0) 0; simp [ditWitnessUh] at h00
  · intro h; have h00 := congrFun (congrFun h 0) 0; simp [ditWitnessUv] at h00
  · exact ditWitnessBlock.contDiff_evalSteered_tanh (by norm_num) (by norm_num) (by norm_num)
  · exact ditWitnessBlock.evalSteered_zero Real.tanh 1 ditWitnessH ditWitnessX
  · intro h; have h00 := congrFun (congrFun h 0) 0
    rw [DiTBlock.evalSteered_apply, Pi.add_apply] at h00; simp [ditWitnessUv] at h00
  · intro h; have h00 := congrFun (congrFun h 0) 0
    rw [DiTBlock.evalSteered_zero_right] at h00
    have hnorm1 : (fun j : Fin 2 ↦ ditWitnessBlock.norm1.eval 1 (ditWitnessX j)) =
        fun _ _ ↦ 0 := by
      ext j a; change ditNorm1.eval 1 (fun _ ↦ if j = 0 then 1 else 2) a = 0
      rw [ditNorm_const ditNorm1]; rfl
    let X' := ditWitnessBlock.selfAttnStep 1 ditWitnessX
    have hX'row0 : X' 0 = fun _ ↦ 1 := by
      ext a; change (ditWitnessBlock.selfAttnStep 1 ditWitnessX) 0 a = 1
      rw [DiTBlock.selfAttnStep_apply, Pi.add_apply, hnorm1]
      change 1 + ditMHA.eval (fullMask 2 2) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 a = 1
      rw [ditMHA_const_val _ 0 0 a, add_zero]
    have htext0 : (fun j : Fin 2 ↦ ditWitnessBlock.textProj.eval (ditWitnessH j)) =
        fun _ _ ↦ 0 := by
      ext j a; fin_cases a <;>
        simp [ditWitnessBlock, ditScaleLayer, ditWitnessH, AffineLayer.eval_apply,
          Matrix.mulVec, dotProduct]
    have htext1 : (fun j : Fin 2 ↦ ditWitnessBlock.textProj.eval
        ((ditWitnessH + ditWitnessUh) j)) = fun _ _ ↦ 2 := by
      ext j a; fin_cases a <;>
        simp [ditWitnessBlock, ditScaleLayer, ditWitnessH, ditWitnessUh,
          AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
    let Xattn0 := ditWitnessBlock.crossAttnStep 1 X' ditWitnessH
    let Xattn1 := ditWitnessBlock.crossAttnStep 1 X' (ditWitnessH + ditWitnessUh)
    have hXa0 : Xattn0 0 = fun _ ↦ 1 := by
      ext a; change (ditWitnessBlock.crossAttnStep 1 X' ditWitnessH) 0 a = 1
      rw [DiTBlock.crossAttnStep_apply, Pi.add_apply, hX'row0, htext0]
      change 1 + ditMHA.eval (fullMask 2 2) _ (fun _ _ ↦ 0) 0 a = 1
      rw [ditMHA_const_val _ 0 0 a, add_zero]
    have hXa1 : Xattn1 0 = fun _ ↦ 3 := by
      ext a; change (ditWitnessBlock.crossAttnStep 1 X' (ditWitnessH + ditWitnessUh)) 0 a = 3
      rw [DiTBlock.crossAttnStep_apply, Pi.add_apply, hX'row0, htext1]
      change 1 + ditMHA.eval (fullMask 2 2) _ (fun _ _ ↦ 2) 0 a = 3
      rw [ditMHA_const_val _ 2 0 a]; norm_num
    have hnorm3_0 : ditWitnessBlock.norm3.eval 1 (Xattn0 0) = ditNorm3.bias := by
      rw [hXa0]; exact ditNorm_const ditNorm3 1
    have hnorm3_1 : ditWitnessBlock.norm3.eval 1 (Xattn1 0) = ditNorm3.bias := by
      rw [hXa1]; exact ditNorm_const ditNorm3 3
    change ditWitnessBlock.mlpStep Real.tanh 1 Xattn1 0 0 =
      ditWitnessBlock.mlpStep Real.tanh 1 Xattn0 0 0 at h00
    rw [DiTBlock.mlpStep_apply, Pi.add_apply, hnorm3_1, hXa1,
      DiTBlock.mlpStep_apply, Pi.add_apply, hnorm3_0, hXa0] at h00
    linarith

end Witnesses

end NeuralNetwork
