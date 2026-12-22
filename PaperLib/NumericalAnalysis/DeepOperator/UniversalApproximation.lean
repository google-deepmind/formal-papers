module

public import PaperLib.NumericalAnalysis.DeepOperator.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.C1Approximation
public import PaperLib.NumericalAnalysis.NeuralNetwork.NonPolynomialUniversal

import Mathlib.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Universal Approximation Theorems for Deep Operator Networks

This module establishes the universal approximation theory for Deep Operator Networks (DeepONets)
on compact operator domains (Chen and Chen 1995; Lu, Jin, Pang, Zhang, and Karniadakis 2021) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Sensor and latent padding and single-hidden-layer `DeepONet` assembly**:
   - `DeepOperator.sensorEmbed`, `DeepOperator.latentEmbed`, `DeepOperator.padSensorPoints`,
     `DeepOperator.sensorEncode_padSensorPoints_comp`;
   - `DeepOperator.DeepONet.padSensors` and `DeepOperator.DeepONet.padLatent` (preserving
     single-hidden-layer depths `branch.length` and `trunk.length` while embedding smaller sensor
     sets and latent spaces into larger ones);
   - `DeepOperator.DeepONet.ofSingleHiddenLayer` and
     `DeepOperator.exists_singleHiddenLayer_deepONet_approx_separable`.
2. **Vector-valued and scalar DeepONet universal approximation**:
   - `DeepOperator.exists_deepONet_approx_compact`: every continuous nonlinear operator
     `G : C(U, C(Y, EuclideanSpace ℝ (Fin d_v)))` on compact `X ⊆ ℝ^{d_x}` (nonempty), compact
     `Y ⊆ ℝ^{d_y}`, and compact `U ⊆ C(X, ℝ^{d_u})` is uniformly approximated within `ε > 0` by a
     single-hidden-layer `DeepONet` (`branch.length = 2`, `trunk.length = 2`) for any continuous
     non-polynomial activation `σ : ℝ → ℝ` and all sufficiently large sensor counts `m ≥ mStar`
     and latent widths `p ≥ pStar`;
   - `DeepOperator.exists_deepONet_scalar_approx_compact`: scalar-valued specialization
     (`d_u = 1`, `d_v = 1`).
3. **Non-vacuity witness**: `DeepOperator.exists_deepONet_approx_witness`.

## Main declarations

- `DeepOperator.sensorEmbed`, `DeepOperator.latentEmbed`, `DeepOperator.padSensorPoints`,
  `DeepOperator.sensorEncode_padSensorPoints_comp`
- `DeepOperator.DeepONet.padSensors`, `DeepOperator.DeepONet.padLatent`,
  `DeepOperator.DeepONet.ofSingleHiddenLayer`
- `DeepOperator.exists_singleHiddenLayer_deepONet_approx_separable`
- `DeepOperator.exists_deepONet_approx_compact`
- `DeepOperator.exists_deepONet_scalar_approx_compact`
- `DeepOperator.exists_deepONet_approx_witness`

## References

* Maxence Lamarque, Luke Bhan, Yuanyuan Shi, Miroslav Krstic, *Adaptive Neural-Operator
  Backstepping Control of a Benchmark Hyperbolic PDE*, arXiv:2401.07862 (2024) (source licensed
  under CC BY 4.0).
-/

public section

namespace DeepOperator

open Filter Set Topology

/-! ### 1. Sensor and Latent Padding and Single-Hidden-Layer DeepONets -/

section PaddingAndAssembly

private lemma sum_fin_dite_lt {M : Type*} [AddCommMonoid M] {p₀ p : ℕ} (hp : p₀ ≤ p)
    (f : Fin p₀ → M) :
    (∑ j : Fin p, if hj : (j : ℕ) < p₀ then f ⟨j.val, hj⟩ else 0) = ∑ j : Fin p₀, f j := by
  have hsub :
      (∑ j : Fin p, if hj : (j : ℕ) < p₀ then f ⟨j.val, hj⟩ else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < p₀),
        if hj : (j : ℕ) < p₀ then f ⟨j.val, hj⟩ else 0 :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ by
      have hnot : ¬ (j : ℕ) < p₀ := fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact dite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)).symm
  rw [hsub]
  symm
  refine Finset.sum_bij (fun (j₀ : Fin p₀) _ ↦ j₀.castLE hp)
    (fun j₀ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j₀.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.castLE_injective hp h)
    (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
    fun j₀ _ ↦ (dite_eq_left_iff.mpr fun h ↦ False.elim (h j₀.isLt)).symm

/-- Canonical embedding of flattened `m₀`-sensor indices into `m`-sensor indices for `m₀ ≤ m`,
mapping `(k, r)` to `(k.castLE hm, r)` under `finProdFinEquiv`. -/
def sensorEmbed (d_u : ℕ) {m₀ m : ℕ} (hm : m₀ ≤ m) :
    Fin (m₀ * d_u) ↪ Fin (m * d_u) where
  toFun q :=
    let kr := finProdFinEquiv.symm q
    finProdFinEquiv (kr.1.castLE hm, kr.2)
  inj' q₁ q₂ hq := by
    have hpair := Prod.ext_iff.mp (finProdFinEquiv.injective hq)
    exact finProdFinEquiv.symm.injective
      (Prod.ext (Fin.castLE_injective hm hpair.1) hpair.2)

@[simp, grind =]
lemma sensorEmbed_apply (d_u : ℕ) {m₀ m : ℕ} (hm : m₀ ≤ m) (k : Fin m₀) (r : Fin d_u) :
    sensorEmbed d_u hm (finProdFinEquiv (k, r)) = finProdFinEquiv (k.castLE hm, r) := by
  change finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv (k, r))).1.castLE hm,
    (finProdFinEquiv.symm (finProdFinEquiv (k, r))).2) = _
  rw [Equiv.symm_apply_apply]

/-- Canonical embedding of `p₀`-latent output channels into `p`-latent channels for `p₀ ≤ p`,
preserving the output coordinate `i : Fin d_v` and embedding `j : Fin p₀` as `j.castLE hp`. -/
def latentEmbed (d_v : ℕ) {p₀ p : ℕ} (hp : p₀ ≤ p) :
    Fin (d_v * p₀) ↪ Fin (d_v * p) where
  toFun q :=
    let ij := finProdFinEquiv.symm q
    finProdFinEquiv (ij.1, ij.2.castLE hp)
  inj' q₁ q₂ hq := by
    have hpair := Prod.ext_iff.mp (finProdFinEquiv.injective hq)
    exact finProdFinEquiv.symm.injective
      (Prod.ext hpair.1 (Fin.castLE_injective hp hpair.2))

@[simp, grind =]
lemma latentEmbed_apply (d_v : ℕ) {p₀ p : ℕ} (hp : p₀ ≤ p) (i : Fin d_v) (j : Fin p₀) :
    latentEmbed d_v hp (finProdFinEquiv (i, j)) = finProdFinEquiv (i, j.castLE hp) := by
  change finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv (i, j))).1,
    (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2.castLE hp) = _
  rw [Equiv.symm_apply_apply]

/-- Range characterization of `latentEmbed`: channel `(i, j)` lies in the range iff `j < p₀`. -/
theorem mem_range_latentEmbed_iff (d_v : ℕ) {p₀ p : ℕ} (hp : p₀ ≤ p)
    (i : Fin d_v) (j : Fin p) :
    finProdFinEquiv (i, j) ∈ Set.range (latentEmbed d_v hp) ↔ (j : ℕ) < p₀ := by
  constructor
  · rintro ⟨q, hq⟩
    change finProdFinEquiv ((finProdFinEquiv.symm q).1,
      (finProdFinEquiv.symm q).2.castLE hp) = finProdFinEquiv (i, j) at hq
    have hj := congrArg Fin.val (Prod.ext_iff.mp (finProdFinEquiv.injective hq)).2
    dsimp only [Fin.val_castLE] at hj
    omega
  · intro hj
    exact ⟨finProdFinEquiv (i, ⟨j.val, hj⟩), by simp⟩

/-- Pad an `m₀`-tuple of sensor locations `s₀` up to `m` sensors by placing fallback point
`x₀` on indices `j ≥ m₀`. -/
def padSensorPoints {d_x m₀ m : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d_x)) (s₀ : Fin m₀ → EuclideanSpace ℝ (Fin d_x)) :
    Fin m → EuclideanSpace ℝ (Fin d_x) :=
  fun j ↦ if hj : (j : ℕ) < m₀ then s₀ ⟨j.val, hj⟩ else x₀

@[simp, grind =]
lemma padSensorPoints_castLE {d_x m₀ m : ℕ} (hm : m₀ ≤ m)
    (x₀ : EuclideanSpace ℝ (Fin d_x)) (s₀ : Fin m₀ → EuclideanSpace ℝ (Fin d_x))
    (k : Fin m₀) :
    padSensorPoints x₀ s₀ (k.castLE hm) = s₀ k := by
  dsimp [padSensorPoints]
  exact dite_eq_left_iff.mpr fun h ↦ False.elim (h k.isLt)

/-- If `s₀` lies in `X` and `x₀ ∈ X`, then every padded sensor location lies in `X`. -/
theorem padSensorPoints_mem {d_x m₀ m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d_x))} {x₀ : EuclideanSpace ℝ (Fin d_x)} (hx₀ : x₀ ∈ X)
    {s₀ : Fin m₀ → EuclideanSpace ℝ (Fin d_x)} (hs₀ : ∀ k, s₀ k ∈ X) (j : Fin m) :
    padSensorPoints x₀ s₀ j ∈ X := by
  dsimp [padSensorPoints]
  split_ifs
  · exact hs₀ _
  · exact hx₀

/-- Sensor encoding on padded sensors pulls back along `sensorEmbed` to the original encoding. -/
theorem sensorEncode_padSensorPoints_comp {d_x d_u m₀ m : ℕ} (hm : m₀ ≤ m)
    (x₀ : EuclideanSpace ℝ (Fin d_x)) (s₀ : Fin m₀ → EuclideanSpace ℝ (Fin d_x))
    (g : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_u)) :
    (fun q ↦ sensorEncode (padSensorPoints x₀ s₀) g (sensorEmbed d_u hm q)) =
      sensorEncode s₀ g := by
  ext q
  rw [← finProdFinEquiv.apply_symm_apply q, sensorEmbed_apply, sensorEncode_finProdFinEquiv,
    sensorEncode_finProdFinEquiv, padSensorPoints_castLE]

private def affinePadIn {m₀ m n : ℕ} (ι : Fin m₀ → Fin m)
    (L : NeuralNetwork.AffineLayer m₀ n) : NeuralNetwork.AffineLayer m n where
  weight := Matrix.of fun i j ↦ ∑ k : Fin m₀, if ι k = j then L.weight i k else 0
  bias := L.bias

private lemma eval_affinePadIn {m₀ m n : ℕ} (ι : Fin m₀ → Fin m)
    (L : NeuralNetwork.AffineLayer m₀ n) (x : Fin m → ℝ) :
    (affinePadIn ι L).eval x = L.eval (fun k ↦ x (ι k)) := by
  ext i
  simp only [NeuralNetwork.AffineLayer.eval_apply, affinePadIn, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

private def chainPadIn {m₀ m : ℕ} (ι : Fin m₀ → Fin m) :
    {n : ℕ} → NeuralNetwork.ANNChain m₀ n → NeuralNetwork.ANNChain m n
  | _, NeuralNetwork.ANNChain.single L => NeuralNetwork.ANNChain.single (affinePadIn ι L)
  | _, NeuralNetwork.ANNChain.cons head tail =>
      NeuralNetwork.ANNChain.cons (affinePadIn ι head) tail

private lemma length_chainPadIn {m₀ m n : ℕ} (ι : Fin m₀ → Fin m)
    (c : NeuralNetwork.ANNChain m₀ n) : (chainPadIn ι c).length = c.length := by
  cases c <;> simp [chainPadIn]

private lemma realize_chainPadIn {m₀ m n : ℕ} (ι : Fin m₀ → Fin m)
    (c : NeuralNetwork.ANNChain m₀ n) (a : ℝ → ℝ) (x : Fin m → ℝ) :
    (chainPadIn ι c).realize a x = c.realize a (fun k ↦ x (ι k)) := by
  cases c <;> simp [chainPadIn, eval_affinePadIn]

private def annPadIn {m₀ m : ℕ} (ι : Fin m₀ → Fin m)
    (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = m₀) : NeuralNetwork.ANN :=
  ⟨m, Φ.outDim, chainPadIn ι (Φ.chain.cast hin rfl)⟩

private lemma length_annPadIn {m₀ m : ℕ} (ι : Fin m₀ → Fin m)
    (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = m₀) :
    (annPadIn ι Φ hin).length = Φ.length := by
  rw [annPadIn, NeuralNetwork.ANN.length_mk, length_chainPadIn,
    NeuralNetwork.ANNChain.length_cast]
  rfl

private lemma realizeAt_annPadIn {m₀ m n : ℕ} (ι : Fin m₀ → Fin m)
    (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = m₀) (hout : Φ.outDim = n) (x : Fin m → ℝ)
    (a : ℝ → ℝ) :
    (annPadIn ι Φ hin).realizeAt a rfl hout x =
      Φ.realizeAt a hin hout (fun k ↦ x (ι k)) := by
  ext i
  simp only [NeuralNetwork.ANN.realizeAt_apply, annPadIn, NeuralNetwork.ANN.realize_mk,
    realize_chainPadIn, NeuralNetwork.ANNChain.realize_cast, NeuralNetwork.castVec_apply,
    Fin.cast_cast]
  rfl

private def affinePadOut {m ℓ₀ ℓ : ℕ} (κ : Fin ℓ₀ ↪ Fin ℓ)
    (L : NeuralNetwork.AffineLayer m ℓ₀) : NeuralNetwork.AffineLayer m ℓ where
  weight := Matrix.of fun i j ↦ ∑ r : Fin ℓ₀, if κ r = i then L.weight r j else 0
  bias := fun i ↦ ∑ r : Fin ℓ₀, if κ r = i then L.bias r else 0

private lemma eval_affinePadOut_emb {m ℓ₀ ℓ : ℕ} (κ : Fin ℓ₀ ↪ Fin ℓ)
    (L : NeuralNetwork.AffineLayer m ℓ₀) (x : Fin m → ℝ) (r₀ : Fin ℓ₀) :
    (affinePadOut κ L).eval x (κ r₀) = L.eval x r₀ := by
  simp only [NeuralNetwork.AffineLayer.eval_apply, affinePadOut, Matrix.mulVec, dotProduct,
    Matrix.of_apply, κ.injective.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma eval_affinePadOut_not_mem {m ℓ₀ ℓ : ℕ} (κ : Fin ℓ₀ ↪ Fin ℓ)
    (L : NeuralNetwork.AffineLayer m ℓ₀) (x : Fin m → ℝ) {i : Fin ℓ}
    (hi : i ∉ Set.range κ) : (affinePadOut κ L).eval x i = 0 := by
  have hne : ∀ r : Fin ℓ₀, κ r ≠ i := fun r h ↦ hi ⟨r, h⟩
  simp [affinePadOut, hne, Matrix.mulVec, dotProduct]

private def chainPadOut {ℓ₀ ℓ : ℕ} (κ : Fin ℓ₀ ↪ Fin ℓ) :
    {m : ℕ} → NeuralNetwork.ANNChain m ℓ₀ → NeuralNetwork.ANNChain m ℓ
  | _, NeuralNetwork.ANNChain.single L => NeuralNetwork.ANNChain.single (affinePadOut κ L)
  | _, NeuralNetwork.ANNChain.cons head tail =>
      NeuralNetwork.ANNChain.cons head (chainPadOut κ tail)

private lemma length_chainPadOut {m ℓ₀ ℓ : ℕ} (κ : Fin ℓ₀ ↪ Fin ℓ)
    (c : NeuralNetwork.ANNChain m ℓ₀) : (chainPadOut κ c).length = c.length := by
  induction c with
  | single _ => simp [chainPadOut]
  | cons _ _ ih => simp [chainPadOut, ih]

private lemma realize_chainPadOut_emb {m ℓ₀ ℓ : ℕ} (κ : Fin ℓ₀ ↪ Fin ℓ)
    (c : NeuralNetwork.ANNChain m ℓ₀) (a : ℝ → ℝ) (x : Fin m → ℝ) (r₀ : Fin ℓ₀) :
    (chainPadOut κ c).realize a x (κ r₀) = c.realize a x r₀ := by
  induction c with
  | single _ =>
      simp only [chainPadOut, NeuralNetwork.ANNChain.realize_single, eval_affinePadOut_emb]
  | cons _ _ ih => simp [chainPadOut, ih]

private lemma realize_chainPadOut_not_mem {m ℓ₀ ℓ : ℕ} (κ : Fin ℓ₀ ↪ Fin ℓ)
    (c : NeuralNetwork.ANNChain m ℓ₀) (a : ℝ → ℝ) (x : Fin m → ℝ) {i : Fin ℓ}
    (hi : i ∉ Set.range κ) :
    (chainPadOut κ c).realize a x i = 0 := by
  induction c with
  | single L =>
      simp only [chainPadOut, NeuralNetwork.ANNChain.realize_single,
        eval_affinePadOut_not_mem κ L _ hi]
  | cons head tail ih => simp [chainPadOut, ih, hi]

private def annPadOut {ℓ₀ ℓ : ℕ} (κ : Fin ℓ₀ ↪ Fin ℓ)
    (Φ : NeuralNetwork.ANN) (hout : Φ.outDim = ℓ₀) : NeuralNetwork.ANN :=
  ⟨Φ.inDim, ℓ, chainPadOut κ (Φ.chain.cast rfl hout)⟩

private lemma length_annPadOut {ℓ₀ ℓ : ℕ} (κ : Fin ℓ₀ ↪ Fin ℓ)
    (Φ : NeuralNetwork.ANN) (hout : Φ.outDim = ℓ₀) :
    (annPadOut κ Φ hout).length = Φ.length := by
  rw [annPadOut, NeuralNetwork.ANN.length_mk, length_chainPadOut,
    NeuralNetwork.ANNChain.length_cast]
  rfl

private lemma realizeAt_annPadOut_emb {m ℓ₀ ℓ : ℕ} (κ : Fin ℓ₀ ↪ Fin ℓ)
    (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = m) (hout : Φ.outDim = ℓ₀) (a : ℝ → ℝ)
    (x : Fin m → ℝ) (r₀ : Fin ℓ₀) :
    (annPadOut κ Φ hout).realizeAt a hin rfl x (κ r₀) = Φ.realizeAt a hin hout x r₀ := by
  simp only [NeuralNetwork.ANN.realizeAt_def, annPadOut, NeuralNetwork.ANN.realize_mk,
    NeuralNetwork.castVec_apply, Fin.cast_refl, id_eq]
  rw [realize_chainPadOut_emb, NeuralNetwork.ANNChain.realize_cast]
  rfl

private lemma realizeAt_annPadOut_not_mem {m ℓ₀ ℓ : ℕ} (κ : Fin ℓ₀ ↪ Fin ℓ)
    (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = m) (hout : Φ.outDim = ℓ₀) (a : ℝ → ℝ)
    (x : Fin m → ℝ) {i : Fin ℓ} (hi : i ∉ Set.range κ) :
    (annPadOut κ Φ hout).realizeAt a hin rfl x i = 0 := by
  simp only [NeuralNetwork.ANN.realizeAt_def, annPadOut, NeuralNetwork.ANN.realize_mk]
  exact realize_chainPadOut_not_mem κ _ a (NeuralNetwork.castVec hin x) hi

namespace DeepONet

/-- Pad a `DeepONet` from `m₀` sensors to `m ≥ m₀` sensors by putting zero weights on extra
columns of the first branch affine layer. Preserves `branch.length` and `trunk.length`. -/
def padSensors {m₀ m d_u trunkInDim outDim latentPerCoord : ℕ} (hm : m₀ ≤ m)
    (D : DeepONet (m₀ * d_u) trunkInDim outDim latentPerCoord) :
    DeepONet (m * d_u) trunkInDim outDim latentPerCoord where
  branch := annPadIn (sensorEmbed d_u hm) D.branch D.branch_inDim
  trunk := D.trunk
  branch_inDim := rfl
  trunk_inDim := D.trunk_inDim
  branch_outDim := D.branch_outDim
  trunk_outDim := D.trunk_outDim

@[simp, grind =]
theorem padSensors_branch_length {m₀ m d_u trunkInDim outDim latentPerCoord : ℕ} (hm : m₀ ≤ m)
    (D : DeepONet (m₀ * d_u) trunkInDim outDim latentPerCoord) :
    (D.padSensors hm).branch.length = D.branch.length :=
  length_annPadIn (sensorEmbed d_u hm) D.branch D.branch_inDim

@[simp, grind =]
theorem padSensors_trunk_length {m₀ m d_u trunkInDim outDim latentPerCoord : ℕ} (hm : m₀ ≤ m)
    (D : DeepONet (m₀ * d_u) trunkInDim outDim latentPerCoord) :
    (D.padSensors hm).trunk.length = D.trunk.length := by
  simp [padSensors]

/-- Branch evaluation of `D.padSensors hm` equals `D.branchEval` on the pulled-back vector. -/
theorem padSensors_branchEval {m₀ m d_u trunkInDim outDim latentPerCoord : ℕ} (hm : m₀ ≤ m)
    (D : DeepONet (m₀ * d_u) trunkInDim outDim latentPerCoord) (a : ℝ → ℝ)
    (g_enc : Fin (m * d_u) → ℝ) :
    (D.padSensors hm).branchEval a g_enc =
      D.branchEval a (fun q ↦ g_enc (sensorEmbed d_u hm q)) :=
  realizeAt_annPadIn (sensorEmbed d_u hm) D.branch D.branch_inDim D.branch_outDim g_enc a

/-- Pointwise realization of `D.padSensors hm` pulls back `g_enc` along `sensorEmbed d_u hm`. -/
@[simp, grind =]
theorem padSensors_eval {m₀ m d_u trunkInDim outDim latentPerCoord : ℕ} (hm : m₀ ≤ m)
    (D : DeepONet (m₀ * d_u) trunkInDim outDim latentPerCoord) (a : ℝ → ℝ)
    (g_enc : Fin (m * d_u) → ℝ) (x : EuclideanSpace ℝ (Fin trunkInDim)) :
    (D.padSensors hm).eval a g_enc x =
      D.eval a (fun q ↦ g_enc (sensorEmbed d_u hm q)) x := by
  ext i
  rw [eval_apply, eval_apply, padSensors_branchEval]
  rfl

/-- Componentwise realization identity for `D.padSensors hm`. -/
theorem padSensors_eval_apply {m₀ m d_u trunkInDim outDim latentPerCoord : ℕ} (hm : m₀ ≤ m)
    (D : DeepONet (m₀ * d_u) trunkInDim outDim latentPerCoord) (a : ℝ → ℝ)
    (g_enc : Fin (m * d_u) → ℝ) (x : EuclideanSpace ℝ (Fin trunkInDim)) (i : Fin outDim) :
    (D.padSensors hm).eval a g_enc x i =
      D.eval a (fun q ↦ g_enc (sensorEmbed d_u hm q)) x i := by
  rw [padSensors_eval]

/-- Evaluating `D.padSensors hm` on `sensorEncode (padSensorPoints x₀ s₀) g` recovers
`D.eval` on `sensorEncode s₀ g` identically. -/
theorem padSensors_eval_sensorEncode {d_x m₀ m d_u trunkInDim outDim latentPerCoord : ℕ}
    (hm : m₀ ≤ m) (D : DeepONet (m₀ * d_u) trunkInDim outDim latentPerCoord) (a : ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d_x)) (s₀ : Fin m₀ → EuclideanSpace ℝ (Fin d_x))
    (g : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_u))
    (x : EuclideanSpace ℝ (Fin trunkInDim)) :
    (D.padSensors hm).eval a (sensorEncode (padSensorPoints x₀ s₀) g) x =
      D.eval a (sensorEncode s₀ g) x := by
  rw [padSensors_eval, sensorEncode_padSensorPoints_comp]

/-- Pad the latent dimension of a `DeepONet` from `p₀` to `p ≥ p₀` by placing zeros in the
final affine readout layers of both `branch` and `trunk` on channels `j ≥ p₀`. Preserves
`branch.length` and `trunk.length`. -/
def padLatent {branchInDim trunkInDim outDim p₀ p : ℕ} (hp : p₀ ≤ p)
    (D : DeepONet branchInDim trunkInDim outDim p₀) :
    DeepONet branchInDim trunkInDim outDim p where
  branch := annPadOut (latentEmbed outDim hp) D.branch D.branch_outDim
  trunk := annPadOut (latentEmbed outDim hp) D.trunk D.trunk_outDim
  branch_inDim := D.branch_inDim
  trunk_inDim := D.trunk_inDim
  branch_outDim := rfl
  trunk_outDim := rfl

@[simp, grind =]
theorem padLatent_branch_length {branchInDim trunkInDim outDim p₀ p : ℕ} (hp : p₀ ≤ p)
    (D : DeepONet branchInDim trunkInDim outDim p₀) :
    (D.padLatent hp).branch.length = D.branch.length :=
  length_annPadOut (latentEmbed outDim hp) D.branch D.branch_outDim

@[simp, grind =]
theorem padLatent_trunk_length {branchInDim trunkInDim outDim p₀ p : ℕ} (hp : p₀ ≤ p)
    (D : DeepONet branchInDim trunkInDim outDim p₀) :
    (D.padLatent hp).trunk.length = D.trunk.length :=
  length_annPadOut (latentEmbed outDim hp) D.trunk D.trunk_outDim

/-- Realization of `D.padLatent hp` agrees identically with `D.eval`. -/
@[simp, grind =]
theorem padLatent_eval {branchInDim trunkInDim outDim p₀ p : ℕ} (hp : p₀ ≤ p)
    (D : DeepONet branchInDim trunkInDim outDim p₀) (a : ℝ → ℝ)
    (g_enc : Fin branchInDim → ℝ) (x : EuclideanSpace ℝ (Fin trunkInDim)) :
    (D.padLatent hp).eval a g_enc x = D.eval a g_enc x := by
  ext i
  rw [eval_apply, eval_apply]
  have hterm : ∀ j : Fin p,
      (D.padLatent hp).branchEval a g_enc (finProdFinEquiv (i, j)) *
        (D.padLatent hp).trunkEval a x (finProdFinEquiv (i, j)) =
      if hj : (j : ℕ) < p₀ then
        D.branchEval a g_enc (finProdFinEquiv (i, ⟨j.val, hj⟩)) *
          D.trunkEval a x (finProdFinEquiv (i, ⟨j.val, hj⟩))
      else 0 := fun j ↦ by
    rw [branchEval_def, trunkEval_def, branchEval_def, trunkEval_def]
    by_cases hj : (j : ℕ) < p₀
    · simp only [hj, ↓reduceDIte]
      have hch : finProdFinEquiv (i, j) =
          latentEmbed outDim hp (finProdFinEquiv (i, (⟨j.val, hj⟩ : Fin p₀))) := by
        rw [latentEmbed_apply]; rfl
      rw [hch]
      exact congrArg₂ (· * ·)
        (realizeAt_annPadOut_emb (latentEmbed outDim hp) D.branch D.branch_inDim
          D.branch_outDim a g_enc (finProdFinEquiv (i, ⟨j.val, hj⟩)))
        (realizeAt_annPadOut_emb (latentEmbed outDim hp) D.trunk D.trunk_inDim
          D.trunk_outDim a x.ofLp (finProdFinEquiv (i, ⟨j.val, hj⟩)))
    · simp only [hj, ↓reduceDIte]
      have hnot : finProdFinEquiv (i, j) ∉ Set.range (latentEmbed outDim hp) := by
        rwa [mem_range_latentEmbed_iff]
      exact mul_eq_zero_of_left
        (realizeAt_annPadOut_not_mem (latentEmbed outDim hp) D.branch D.branch_inDim
          D.branch_outDim a g_enc hnot) _
  simp_rw [hterm]
  exact sum_fin_dite_lt hp fun k ↦
    D.branchEval a g_enc (finProdFinEquiv (i, k)) *
      D.trunkEval a x (finProdFinEquiv (i, k))

/-- Componentwise realization identity for `D.padLatent hp`. -/
theorem padLatent_eval_apply {branchInDim trunkInDim outDim p₀ p : ℕ} (hp : p₀ ≤ p)
    (D : DeepONet branchInDim trunkInDim outDim p₀) (a : ℝ → ℝ)
    (g_enc : Fin branchInDim → ℝ) (x : EuclideanSpace ℝ (Fin trunkInDim)) (i : Fin outDim) :
    (D.padLatent hp).eval a g_enc x i = D.eval a g_enc x i := by
  rw [padLatent_eval]

/-- Construct a `DeepONet` whose branch and trunk subnetworks are single-hidden-layer multi-output
networks (`ANN.singleHiddenLayerMulti`), hence both satisfy `length = 2`. -/
def ofSingleHiddenLayer {branchInDim trunkInDim outDim latentPerCoord N_b N_t : ℕ}
    (W₁_b : Matrix (Fin N_b) (Fin branchInDim) ℝ) (b₁_b : Fin N_b → ℝ)
    (W₂_b : Matrix (Fin (outDim * latentPerCoord)) (Fin N_b) ℝ)
    (W₁_t : Matrix (Fin N_t) (Fin trunkInDim) ℝ) (b₁_t : Fin N_t → ℝ)
    (W₂_t : Matrix (Fin (outDim * latentPerCoord)) (Fin N_t) ℝ) :
    DeepONet branchInDim trunkInDim outDim latentPerCoord where
  branch := NeuralNetwork.ANN.singleHiddenLayerMulti W₁_b b₁_b W₂_b
  trunk := NeuralNetwork.ANN.singleHiddenLayerMulti W₁_t b₁_t W₂_t
  branch_inDim := rfl
  trunk_inDim := rfl
  branch_outDim := rfl
  trunk_outDim := rfl

@[simp, grind =]
theorem ofSingleHiddenLayer_branch_length
    {branchInDim trunkInDim outDim latentPerCoord N_b N_t : ℕ}
    (W₁_b : Matrix (Fin N_b) (Fin branchInDim) ℝ) (b₁_b : Fin N_b → ℝ)
    (W₂_b : Matrix (Fin (outDim * latentPerCoord)) (Fin N_b) ℝ)
    (W₁_t : Matrix (Fin N_t) (Fin trunkInDim) ℝ) (b₁_t : Fin N_t → ℝ)
    (W₂_t : Matrix (Fin (outDim * latentPerCoord)) (Fin N_t) ℝ) :
    (ofSingleHiddenLayer W₁_b b₁_b W₂_b W₁_t b₁_t W₂_t).branch.length = 2 := by
  simp [ofSingleHiddenLayer]

@[simp, grind =]
theorem ofSingleHiddenLayer_trunk_length
    {branchInDim trunkInDim outDim latentPerCoord N_b N_t : ℕ}
    (W₁_b : Matrix (Fin N_b) (Fin branchInDim) ℝ) (b₁_b : Fin N_b → ℝ)
    (W₂_b : Matrix (Fin (outDim * latentPerCoord)) (Fin N_b) ℝ)
    (W₁_t : Matrix (Fin N_t) (Fin trunkInDim) ℝ) (b₁_t : Fin N_t → ℝ)
    (W₂_t : Matrix (Fin (outDim * latentPerCoord)) (Fin N_t) ℝ) :
    (ofSingleHiddenLayer W₁_b b₁_b W₂_b W₁_t b₁_t W₂_t).trunk.length = 2 := by
  simp [ofSingleHiddenLayer]

/-- Coordinate branch realization formula for `DeepONet.ofSingleHiddenLayer`. -/
theorem ofSingleHiddenLayer_branchEval_apply
    {branchInDim trunkInDim outDim latentPerCoord N_b N_t : ℕ}
    (W₁_b : Matrix (Fin N_b) (Fin branchInDim) ℝ) (b₁_b : Fin N_b → ℝ)
    (W₂_b : Matrix (Fin (outDim * latentPerCoord)) (Fin N_b) ℝ)
    (W₁_t : Matrix (Fin N_t) (Fin trunkInDim) ℝ) (b₁_t : Fin N_t → ℝ)
    (W₂_t : Matrix (Fin (outDim * latentPerCoord)) (Fin N_t) ℝ)
    (a : ℝ → ℝ) (g_enc : Fin branchInDim → ℝ) (q : Fin (outDim * latentPerCoord)) :
    (ofSingleHiddenLayer W₁_b b₁_b W₂_b W₁_t b₁_t W₂_t).branchEval a g_enc q =
      ∑ r : Fin N_b, W₂_b q r * a ((W₁_b.mulVec g_enc) r + b₁_b r) := by
  simp [ofSingleHiddenLayer, branchEval_def]

/-- Coordinate trunk realization formula for `DeepONet.ofSingleHiddenLayer`. -/
theorem ofSingleHiddenLayer_trunkEval_apply
    {branchInDim trunkInDim outDim latentPerCoord N_b N_t : ℕ}
    (W₁_b : Matrix (Fin N_b) (Fin branchInDim) ℝ) (b₁_b : Fin N_b → ℝ)
    (W₂_b : Matrix (Fin (outDim * latentPerCoord)) (Fin N_b) ℝ)
    (W₁_t : Matrix (Fin N_t) (Fin trunkInDim) ℝ) (b₁_t : Fin N_t → ℝ)
    (W₂_t : Matrix (Fin (outDim * latentPerCoord)) (Fin N_t) ℝ)
    (a : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin trunkInDim)) (q : Fin (outDim * latentPerCoord)) :
    (ofSingleHiddenLayer W₁_b b₁_b W₂_b W₁_t b₁_t W₂_t).trunkEval a x q =
      ∑ r : Fin N_t, W₂_t q r * a ((W₁_t.mulVec x.ofLp) r + b₁_t r) := by
  simp [ofSingleHiddenLayer, trunkEval_def]

/-- Componentwise readout formula for `DeepONet.ofSingleHiddenLayer`. -/
theorem ofSingleHiddenLayer_eval_apply
    {branchInDim trunkInDim outDim latentPerCoord N_b N_t : ℕ}
    (W₁_b : Matrix (Fin N_b) (Fin branchInDim) ℝ) (b₁_b : Fin N_b → ℝ)
    (W₂_b : Matrix (Fin (outDim * latentPerCoord)) (Fin N_b) ℝ)
    (W₁_t : Matrix (Fin N_t) (Fin trunkInDim) ℝ) (b₁_t : Fin N_t → ℝ)
    (W₂_t : Matrix (Fin (outDim * latentPerCoord)) (Fin N_t) ℝ)
    (a : ℝ → ℝ) (g_enc : Fin branchInDim → ℝ) (x : EuclideanSpace ℝ (Fin trunkInDim))
    (i : Fin outDim) :
    (ofSingleHiddenLayer W₁_b b₁_b W₂_b W₁_t b₁_t W₂_t).eval a g_enc x i =
      ∑ j : Fin latentPerCoord,
        (∑ r : Fin N_b, W₂_b (finProdFinEquiv (i, j)) r * a ((W₁_b.mulVec g_enc) r + b₁_b r)) *
        (∑ r : Fin N_t, W₂_t (finProdFinEquiv (i, j)) r * a ((W₁_t.mulVec x.ofLp) r + b₁_t r)) := by
  rw [eval_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ofSingleHiddenLayer_branchEval_apply, ofSingleHiddenLayer_trunkEval_apply]

end DeepONet

private lemma exists_bound_fin_compact {ι E : Type*} [Finite ι] [TopologicalSpace E]
    {K : Set E} (hK : IsCompact K) {F : ι → E → ℝ} (hF : ∀ q, ContinuousOn (F q) K) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ q (x : E), x ∈ K → |F q x| ≤ M := by
  cases nonempty_fintype ι
  rcases K.eq_empty_or_nonempty with rfl | _
  · exact ⟨1, le_rfl, fun _ _ hx ↦ False.elim hx⟩
  · rcases isEmpty_or_nonempty ι with hι | _
    · exact ⟨1, le_rfl, fun q ↦ hι.elim q⟩
    · have hq : ∀ q : ι, ∃ B : ℝ, ∀ x ∈ K, |F q x| ≤ B := fun q ↦ by
        obtain ⟨B, hB⟩ := (hK.image_of_continuousOn (hF q).norm).isBounded.subset_closedBall 0
        exact ⟨B, fun x hx ↦ by
          simpa [Metric.mem_closedBall, dist_zero_right] using hB ⟨x, hx, rfl⟩⟩
      choose B hB using hq
      refine ⟨max 1 (Finset.univ.sup' Finset.univ_nonempty B), le_max_left _ _, fun q x hx ↦ ?_⟩
      exact (hB q x hx).trans ((Finset.le_sup' B (Finset.mem_univ q)).trans (le_max_right _ _))

private lemma euclid_norm_lt_of_coord_lt {d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ : 0 ≤ δ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ∀ i : Fin d, |v i| < δ) :
    ‖v‖ < (d : ℝ) * δ := by
  have hsq : ‖v‖ ^ 2 < ((d : ℝ) * δ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have hterm : ∀ i : Fin d, (v i) ^ 2 < δ ^ 2 := fun i ↦ by
      rcases abs_lt.mp (hv i) with ⟨h1, h2⟩
      exact sq_lt_sq' h1 h2
    have hd1 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
      nlinarith [show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd]
    calc
      ∑ i : Fin d, (v i) ^ 2 < ∑ _i : Fin d, δ ^ 2 :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hterm i
      _ = (d : ℝ) * δ ^ 2 := by simp
      _ ≤ (d : ℝ) ^ 2 * δ ^ 2 := mul_le_mul_of_nonneg_right hd1 (sq_nonneg δ)
      _ = ((d : ℝ) * δ) ^ 2 := by ring
  nlinarith [norm_nonneg v, mul_nonneg (Nat.cast_nonneg d) hδ]

/-- Any separable finite-sum tensor representation `∑ k : Fin p₀, g i k u * f i k y` of
continuous functions on compact sets `K_b × Y` is uniformly approximated within `ε > 0` by a
single-hidden-layer `DeepONet` (`branch.length = 2`, `trunk.length = 2`) with any continuous
non-polynomial activation `σ`. -/
theorem exists_singleHiddenLayer_deepONet_approx_separable
    {d_b d_y d_v p₀ : ℕ}
    {K_b : Set (EuclideanSpace ℝ (Fin d_b))} (hKb : IsCompact K_b)
    {Y : Set (EuclideanSpace ℝ (Fin d_y))} (hY : IsCompact Y)
    {g : Fin d_v → Fin p₀ → EuclideanSpace ℝ (Fin d_b) → ℝ}
    {f : Fin d_v → Fin p₀ → EuclideanSpace ℝ (Fin d_y) → ℝ}
    (hg : ∀ i k, ContinuousOn (g i k) K_b) (hf : ∀ i k, ContinuousOn (f i k) Y)
    {σ : ℝ → ℝ} (hσ : Continuous σ) (hnotpoly : ¬ NeuralNetwork.IsPolynomialFun σ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D : DeepONet d_b d_y d_v p₀,
      D.branch.length = 2 ∧ D.trunk.length = 2 ∧
      ∀ u ∈ K_b, ∀ y ∈ Y,
        ‖D.eval σ u.ofLp y -
          WithLp.toLp 2 (fun i : Fin d_v ↦ ∑ k : Fin p₀, g i k u * f i k y)‖ < ε := by
  by_cases hdv : d_v = 0
  · subst hdv
    refine ⟨DeepONet.ofSingleHiddenLayer (latentPerCoord := p₀)
      (0 : Matrix (Fin 0) _ ℝ) 0 0 (0 : Matrix (Fin 0) _ ℝ) 0 0,
      rfl, rfl, fun u _ y _ ↦ ?_⟩
    rw [Subsingleton.elim (_ - _) (0 : EuclideanSpace ℝ (Fin 0)), norm_zero]
    exact hε
  by_cases hp₀ : p₀ = 0
  · subst hp₀
    refine ⟨DeepONet.ofSingleHiddenLayer (latentPerCoord := 0)
      (0 : Matrix (Fin 0) _ ℝ) 0 0 (0 : Matrix (Fin 0) _ ℝ) 0 0,
      rfl, rfl, fun u _ y _ ↦ ?_⟩
    have hz : (DeepONet.ofSingleHiddenLayer (latentPerCoord := 0)
        (0 : Matrix (Fin 0) (Fin d_b) ℝ) 0 0 (0 : Matrix (Fin 0) (Fin d_y) ℝ) 0 0).eval
          σ u.ofLp y -
        WithLp.toLp 2 (fun i : Fin d_v ↦ ∑ k : Fin 0, g i k u * f i k y) = 0 := by
      ext i
      simp
    rw [hz, norm_zero]
    exact hε
  have hdv_pos : 0 < d_v := Nat.pos_of_ne_zero hdv
  have hp_pos : 0 < p₀ := Nat.pos_of_ne_zero hp₀
  have hdv_real : (0 : ℝ) < (d_v : ℝ) := Nat.cast_pos.mpr hdv_pos
  have hp_real : (0 : ℝ) < (p₀ : ℝ) := Nat.cast_pos.mpr hp_pos
  obtain ⟨M_g, _, hMg⟩ := exists_bound_fin_compact hKb
    (F := fun q : Fin d_v × Fin p₀ ↦ g q.1 q.2) (fun q ↦ hg q.1 q.2)
  obtain ⟨M_f, _, hMf⟩ := exists_bound_fin_compact hY
    (F := fun q : Fin d_v × Fin p₀ ↦ f q.1 q.2) (fun q ↦ hf q.1 q.2)
  let δ : ℝ := ε / (d_v : ℝ)
  have hδ : 0 < δ := div_pos hε hdv_real
  let δ_b : ℝ := δ / (2 * (p₀ : ℝ) * M_f)
  let δ_t : ℝ := δ / (2 * (p₀ : ℝ) * (M_g + 1))
  obtain ⟨N_b, W₁_b, b₁_b, W₂_b, hbr⟩ :=
    NeuralNetwork.exists_singleHiddenLayerMulti_approx_compact_of_not_polynomial
      hσ hnotpoly hKb
      (fun q ↦ hg (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2)
      (ε := min 1 δ_b) (lt_min one_pos (div_pos hδ (by positivity)))
  obtain ⟨N_t, W₁_t, b₁_t, W₂_t, htr⟩ :=
    NeuralNetwork.exists_singleHiddenLayerMulti_approx_compact_of_not_polynomial
      hσ hnotpoly hY
      (fun q ↦ hf (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2)
      (ε := δ_t) (div_pos hδ (by positivity))
  let D : DeepONet d_b d_y d_v p₀ :=
    DeepONet.ofSingleHiddenLayer W₁_b b₁_b W₂_b W₁_t b₁_t W₂_t
  refine ⟨D, rfl, rfl, fun u hu y hy ↦ ?_⟩
  have hcoord : ∀ i : Fin d_v,
      |(D.eval σ u.ofLp y -
        WithLp.toLp 2 (fun i : Fin d_v ↦ ∑ k : Fin p₀, g i k u * f i k y)) i| < δ := fun i ↦ by
    simp only [PiLp.sub_apply, D, DeepONet.ofSingleHiddenLayer_eval_apply]
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ k : Fin p₀,
        |(∑ r : Fin N_b, W₂_b (finProdFinEquiv (i, k)) r *
            σ ((W₁_b.mulVec u.ofLp) r + b₁_b r)) *
          (∑ r : Fin N_t, W₂_t (finProdFinEquiv (i, k)) r *
            σ ((W₁_t.mulVec y.ofLp) r + b₁_t r)) -
          g i k u * f i k y| < δ / (p₀ : ℝ) := fun k ↦ by
      let q := finProdFinEquiv (i, k)
      set br := (NeuralNetwork.ANN.singleHiddenLayerMulti W₁_b b₁_b W₂_b).realize σ u.ofLp q
      set tr := (NeuralNetwork.ANN.singleHiddenLayerMulti W₁_t b₁_t W₂_t).realize σ y.ofLp q
      rw [← NeuralNetwork.ANN.realize_singleHiddenLayerMulti_apply W₁_b b₁_b W₂_b σ u.ofLp q,
        ← NeuralNetwork.ANN.realize_singleHiddenLayerMulti_apply W₁_t b₁_t W₂_t σ y.ofLp q]
      have hq_symm : finProdFinEquiv.symm q = (i, k) := Equiv.symm_apply_apply _ _
      have hbr_err : |br - g i k u| < min 1 δ_b := by
        simpa [br, hq_symm] using (hbr u hu).2 q
      have htr_err : |tr - f i k y| < δ_t := by
        simpa [tr, hq_symm] using (htr y hy).2 q
      have hbr_bd : |br| ≤ M_g + 1 := by
        have h1 : |br - g i k u| < 1 := hbr_err.trans_le (min_le_left _ _)
        have h2 : |g i k u| ≤ M_g := hMg (i, k) u hu
        linarith [abs_sub_abs_le_abs_sub br (g i k u)]
      have hf_bd : |f i k y| ≤ M_f := hMf (i, k) y hy
      have hterm1 : |(br - g i k u) * f i k y| < δ / (2 * (p₀ : ℝ)) := by
        rw [abs_mul]
        calc
          |br - g i k u| * |f i k y| ≤ |br - g i k u| * M_f :=
            mul_le_mul_of_nonneg_left hf_bd (abs_nonneg _)
          _ < δ_b * M_f :=
            mul_lt_mul_of_pos_right (hbr_err.trans_le (min_le_right _ _)) (by positivity)
          _ = δ / (2 * (p₀ : ℝ)) := by dsimp [δ_b]; field_simp [show M_f ≠ 0 by positivity]
      have hterm2 : |br * (tr - f i k y)| < δ / (2 * (p₀ : ℝ)) := by
        rw [abs_mul]
        calc
          |br| * |tr - f i k y| ≤ (M_g + 1) * |tr - f i k y| :=
            mul_le_mul_of_nonneg_right hbr_bd (abs_nonneg _)
          _ < (M_g + 1) * δ_t := mul_lt_mul_of_pos_left htr_err (by positivity)
          _ = δ / (2 * (p₀ : ℝ)) := by dsimp [δ_t]; field_simp [show M_g + 1 ≠ 0 by positivity]
      have hsplit : br * tr - g i k u * f i k y =
          (br - g i k u) * f i k y + br * (tr - f i k y) := by ring
      have hhalf : δ / (2 * (p₀ : ℝ)) + δ / (2 * (p₀ : ℝ)) = δ / (p₀ : ℝ) := by ring
      rw [hsplit]
      exact (abs_add_le _ _).trans_lt ((add_lt_add hterm1 hterm2).trans_eq hhalf)
    have : Nonempty (Fin p₀) := ⟨⟨0, hp_pos⟩⟩
    exact (Finset.abs_sum_le_sum_abs _ _).trans_lt
      ((Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ hterm k).trans_eq
        (by simp [mul_div_cancel₀ _ hp_real.ne']))
  exact (euclid_norm_lt_of_coord_lt hdv_pos hδ.le hcoord).trans_eq
    (by dsimp [δ]; field_simp [hdv_real.ne'])

end PaddingAndAssembly

/-! ### 2. DeepONet Universal Approximation Theorems -/

section DeepONetUniversal

private def tensorSubalgebra {U Y : Type*} [TopologicalSpace U] [TopologicalSpace Y] :
    Subalgebra ℝ C(U × Y, ℝ) where
  carrier :=
    {f | ∃ (n : ℕ) (a : Fin n → C(U, ℝ)) (b : Fin n → C(Y, ℝ)),
      f = ∑ k : Fin n, (a k).comp ContinuousMap.fst * (b k).comp ContinuousMap.snd}
  mul_mem' := by
    rintro f₁ f₂ ⟨n₁, a₁, b₁, rfl⟩ ⟨n₂, a₂, b₂, rfl⟩
    refine ⟨n₁ * n₂,
      fun p ↦ a₁ (finProdFinEquiv.symm p).1 * a₂ (finProdFinEquiv.symm p).2,
      fun p ↦ b₁ (finProdFinEquiv.symm p).1 * b₂ (finProdFinEquiv.symm p).2, ?_⟩
    ext ⟨u, y⟩
    simp only [FunLike.coe_mul, FunLike.coe_sum, Finset.sum_apply, Pi.mul_apply,
      ContinuousMap.comp_apply, ContinuousMap.fst_apply, ContinuousMap.snd_apply]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type', ← finProdFinEquiv.sum_comp]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Equiv.symm_apply_apply]
    ring
  add_mem' := by
    rintro f₁ f₂ ⟨n₁, a₁, b₁, rfl⟩ ⟨n₂, a₂, b₂, rfl⟩
    refine ⟨n₁ + n₂, Fin.addCases a₁ a₂, Fin.addCases b₁ b₂, ?_⟩
    ext ⟨u, y⟩
    simp [Fin.sum_univ_add]
  algebraMap_mem' c := by
    refine ⟨1, fun _ ↦ ContinuousMap.const U c, fun _ ↦ 1, ?_⟩
    ext ⟨u, y⟩
    simp

private lemma tensorSubalgebra_separatesPoints
    {d_x d_y d_u : ℕ} {X : Set (EuclideanSpace ℝ (Fin d_x))}
    {Y : Set (EuclideanSpace ℝ (Fin d_y))} {U : Set C(X, EuclideanSpace ℝ (Fin d_u))} :
    (tensorSubalgebra (U := U) (Y := Y)).SeparatesPoints := by
  rintro ⟨u₁, y₁⟩ ⟨u₂, y₂⟩ hne
  by_cases hu : u₁ = u₂
  · have hy : y₁ ≠ y₂ := fun h ↦ hne (Prod.ext hu h)
    have hcoord : ∃ j : Fin d_y, y₁.val j ≠ y₂.val j := by
      by_contra! hall; exact hy (Subtype.ext (PiLp.ext hall))
    obtain ⟨j, hj⟩ := hcoord
    let b : C(Y, ℝ) := ⟨fun y : Y ↦ y.val j,
      (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtypeVal)⟩
    let g : C(U × Y, ℝ) := b.comp ContinuousMap.snd
    refine ⟨⇑g, ⟨g, ⟨1, fun _ ↦ 1, fun _ ↦ b, by simp [g]⟩, rfl⟩, ?_⟩
    simpa [g, b] using hj
  · have hcoord : ∃ (x : X) (r : Fin d_u), (u₁.val x) r ≠ (u₂.val x) r := by
      by_contra! hall; exact hu (Subtype.ext (by ext x r; exact hall x r))
    obtain ⟨x, r, hxr⟩ := hcoord
    let a : C(U, ℝ) := ⟨fun u : U ↦ (u.val x) r,
      (continuous_apply r).comp ((PiLp.continuous_ofLp 2 _).comp
        ((continuous_eval_const x).comp continuous_subtypeVal))⟩
    let g : C(U × Y, ℝ) := a.comp ContinuousMap.fst
    refine ⟨⇑g, ⟨g, ⟨1, fun _ ↦ a, fun _ ↦ 1, by simp [g]⟩, rfl⟩, ?_⟩
    simpa [g, a] using hxr

private noncomputable def sensorEvalAlg {d_x d_u : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin d_x))) (U : Set C(X, EuclideanSpace ℝ (Fin d_u))) :
    MvPolynomial (X × Fin d_u) ℝ →ₐ[ℝ] C(U, ℝ) :=
  MvPolynomial.aeval fun p : X × Fin d_u ↦
    ⟨fun u : U ↦ (u.val p.1) p.2,
      (continuous_apply p.2).comp ((PiLp.continuous_ofLp 2 _).comp
        ((continuous_eval_const p.1).comp continuous_subtypeVal))⟩

private lemma sensorEvalAlg_apply {d_x d_u : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin d_x))) (U : Set C(X, EuclideanSpace ℝ (Fin d_u)))
    (Q : MvPolynomial (X × Fin d_u) ℝ) (u : U) :
    sensorEvalAlg X U Q u = MvPolynomial.eval (fun p : X × Fin d_u ↦ (u.val p.1) p.2) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [sensorEvalAlg]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
      rw [map_mul, mul_apply, hp]
      dsimp [sensorEvalAlg]
      simp

private lemma sensorEvalAlg_range_separatesPoints {d_x d_u : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin d_x))) (U : Set C(X, EuclideanSpace ℝ (Fin d_u))) :
    (sensorEvalAlg X U).range.SeparatesPoints := by
  intro u₁ u₂ hne
  have hcoord : ∃ (x : X) (r : Fin d_u), (u₁.val x) r ≠ (u₂.val x) r := by
    by_contra! hall; exact hne (Subtype.ext (by ext x r; exact hall x r))
  obtain ⟨x, r, hxr⟩ := hcoord
  refine ⟨⇑(sensorEvalAlg X U (MvPolynomial.X (x, r))),
    ⟨sensorEvalAlg X U (MvPolynomial.X (x, r)), ⟨MvPolynomial.X (x, r), rfl⟩, rfl⟩, ?_⟩
  simpa [sensorEvalAlg_apply] using hxr

private lemma mvPolynomial_eval_congr_support {σ R : Type*} [CommSemiring R]
    {Q : MvPolynomial σ R} {v₁ v₂ : σ → R}
    (h : ∀ d ∈ Q.support, ∀ p ∈ d.support, v₁ p = v₂ p) :
    MvPolynomial.eval v₁ Q = MvPolynomial.eval v₂ Q := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  congr 1
  exact Finset.prod_congr rfl fun p hp ↦ by rw [h d hd p hp]

/-- **DeepONet Universal Approximation Theorem (Chen & Chen 1995; Lu et al. 2021)**:
given compact `X ⊆ ℝ^{d_x}` (nonempty), compact `Y ⊆ ℝ^{d_y}`, compact `U ⊆ C(X, ℝ^{d_u})`, a
continuous nonlinear operator `G : C(U, C(Y, ℝ^{d_v}))`, a continuous non-polynomial activation
`σ : ℝ → ℝ`, and `ε > 0`, there exist thresholds `mStar` and `pStar` such that for all
`m ≥ mStar` and `p ≥ pStar`, there exist `m` sensors `sensors : Fin m → X` and a
single-hidden-layer `DeepONet` (`branch.length = 2`, `trunk.length = 2`) uniformly approximating `G`
within `ε` on `U × Y`. -/
theorem exists_deepONet_approx_compact
    {d_x d_y d_u d_v : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d_x))} (_hX : IsCompact X) (hX_ne : X.Nonempty)
    {Y : Set (EuclideanSpace ℝ (Fin d_y))} (hY : IsCompact Y)
    {U : Set C(X, EuclideanSpace ℝ (Fin d_u))} (hU : IsCompact U)
    (G : C(U, C(Y, EuclideanSpace ℝ (Fin d_v))))
    {σ : ℝ → ℝ} (hσ : Continuous σ) (hnotpoly : ¬ NeuralNetwork.IsPolynomialFun σ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ mStar pStar : ℕ, ∀ m p : ℕ, mStar ≤ m → pStar ≤ p →
      ∃ (sensors : Fin m → EuclideanSpace ℝ (Fin d_x))
        (D : DeepONet (m * d_u) d_y d_v p),
        (∀ j, sensors j ∈ X) ∧ D.branch.length = 2 ∧ D.trunk.length = 2 ∧
        ∀ (u : U) (y : Y),
          ‖G u y - D.eval σ
            (sensorEncode sensors (fun x ↦ @dite _ (x ∈ X) (Classical.propDecidable _)
              (fun hx ↦ u.val ⟨x, hx⟩) (fun _ ↦ 0))) y.val‖ < ε := by
  classical
  let x₀ : EuclideanSpace ℝ (Fin d_x) := hX_ne.some
  have hx₀ : x₀ ∈ X := hX_ne.some_mem
  by_cases hdv : d_v = 0
  · subst hdv
    refine ⟨1, 1, fun m p _ _ ↦ ⟨fun _ ↦ x₀,
      DeepONet.ofSingleHiddenLayer (latentPerCoord := p)
        (0 : Matrix (Fin 0) _ ℝ) 0 0 (0 : Matrix (Fin 0) _ ℝ) 0 0,
      fun _ ↦ hx₀, rfl, rfl, fun u y ↦ ?_⟩⟩
    rw [Subsingleton.elim (_ - _) (0 : EuclideanSpace ℝ (Fin 0)), norm_zero]
    exact hε
  rcases U.eq_empty_or_nonempty with hU_emp | hU_ne
  · refine ⟨1, 1, fun m p _ _ ↦ ⟨fun _ ↦ x₀,
      DeepONet.ofSingleHiddenLayer (latentPerCoord := p)
        (0 : Matrix (Fin 0) _ ℝ) 0 0 (0 : Matrix (Fin 0) _ ℝ) 0 0,
      fun _ ↦ hx₀, rfl, rfl, fun u _ ↦ False.elim (by simpa [hU_emp] using u.property)⟩⟩
  rcases Y.eq_empty_or_nonempty with hY_emp | hY_ne
  · refine ⟨1, 1, fun m p _ _ ↦ ⟨fun _ ↦ x₀,
      DeepONet.ofSingleHiddenLayer (latentPerCoord := p)
        (0 : Matrix (Fin 0) _ ℝ) 0 0 (0 : Matrix (Fin 0) _ ℝ) 0 0,
      fun _ ↦ hx₀, rfl, rfl, fun _ y ↦ False.elim (by simpa [hY_emp] using y.property)⟩⟩
  have : CompactSpace U := isCompact_iff_compactSpace.mp hU
  have : CompactSpace Y := isCompact_iff_compactSpace.mp hY
  have : Nonempty U := hU_ne.coe_sort
  have : Nonempty Y := hY_ne.coe_sort
  have hdv_pos : 0 < d_v := Nat.pos_of_ne_zero hdv
  have hdv_real : (0 : ℝ) < (d_v : ℝ) := Nat.cast_pos.mpr hdv_pos
  have hG_unc : Continuous (Function.uncurry fun u : U ↦ fun y : Y ↦ G u y) :=
    ContinuousMap.continuous_uncurry_of_continuous G
  let δ : ℝ := ε / (3 * (d_v : ℝ))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hcoord_approx : ∀ i : Fin d_v, ∃ (n : ℕ) (a : Fin n → C(U, ℝ)) (b : Fin n → C(Y, ℝ)),
      ∀ (u : U) (y : Y), |(G u y) i - ∑ k : Fin n, a k u * b k y| < δ := fun i ↦ by
    let Gi : C(U × Y, ℝ) := ⟨fun p : U × Y ↦ (G p.1 p.2) i,
      (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp hG_unc)⟩
    obtain ⟨⟨_, ⟨n, a, b, rfl⟩⟩, hf_dist⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
        (tensorSubalgebra (U := U) (Y := Y)) tensorSubalgebra_separatesPoints Gi δ hδ
    refine ⟨n, a, b, fun u y ↦ ?_⟩
    have hpt := (ContinuousMap.norm_coe_le_norm
      ((∑ k : Fin n, (a k).comp ContinuousMap.fst * (b k).comp ContinuousMap.snd) - Gi)
      (u, y)).trans_lt hf_dist
    simpa [Gi, sub_apply, Real.norm_eq_abs, abs_sub_comm] using hpt
  choose n_i a_i b_i happrox_i using hcoord_approx
  let p₀ : ℕ := max 1 (Finset.univ.sup n_i)
  have hp₀_pos : 0 < p₀ := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hp₀_real : (0 : ℝ) < (p₀ : ℝ) := Nat.cast_pos.mpr hp₀_pos
  let a : Fin d_v → Fin p₀ → C(U, ℝ) :=
    fun i k ↦ if hk : (k : ℕ) < n_i i then a_i i ⟨k.val, hk⟩ else 0
  let b : Fin d_v → Fin p₀ → C(Y, ℝ) :=
    fun i k ↦ if hk : (k : ℕ) < n_i i then b_i i ⟨k.val, hk⟩ else 0
  have happrox_unif : ∀ (i : Fin d_v) (u : U) (y : Y),
      |(G u y) i - ∑ k : Fin p₀, a i k u * b i k y| < δ := fun i u y ↦ by
    have hle : n_i i ≤ p₀ := (Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)
    have hterm : ∀ k : Fin p₀, a i k u * b i k y =
        if hk : (k : ℕ) < n_i i then a_i i ⟨k.val, hk⟩ u * b_i i ⟨k.val, hk⟩ y else 0 := fun k ↦ by
      by_cases hk : (k : ℕ) < n_i i <;> simp [a, b, hk]
    simp_rw [hterm, sum_fin_dite_lt hle (fun k ↦ a_i i k u * b_i i k y)]
    exact happrox_i i u y
  have hMb : ∃ M_b : ℝ, 1 ≤ M_b ∧ ∀ (i : Fin d_v) (k : Fin p₀) (y : Y), |b i k y| ≤ M_b := by
    have : Nonempty (Fin d_v × Fin p₀) := ⟨(⟨0, hdv_pos⟩, ⟨0, hp₀_pos⟩)⟩
    refine ⟨max 1 (Finset.univ.sup' Finset.univ_nonempty (fun q : Fin d_v × Fin p₀ ↦ ‖b q.1 q.2‖)),
      le_max_left _ _, fun i k y ↦ ?_⟩
    have hle := ContinuousMap.norm_coe_le_norm (b i k) y
    rw [Real.norm_eq_abs] at hle
    exact hle.trans ((Finset.le_sup' (fun q : Fin d_v × Fin p₀ ↦ ‖b q.1 q.2‖)
      (Finset.mem_univ (i, k))).trans (le_max_right _ _))
  obtain ⟨M_b, _, hMb⟩ := hMb
  let δ_a : ℝ := δ / ((p₀ : ℝ) * M_b)
  have hδa : 0 < δ_a := div_pos hδ (by positivity)
  have hpoly_approx : ∀ q : Fin d_v × Fin p₀, ∃ Q : MvPolynomial (X × Fin d_u) ℝ,
      ∀ u : U, |sensorEvalAlg X U Q u - a q.1 q.2 u| < δ_a := fun q ↦ by
    obtain ⟨⟨_, hf_mem⟩, hdist⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
        (sensorEvalAlg X U).range (sensorEvalAlg_range_separatesPoints X U)
        (a q.1 q.2) δ_a hδa
    obtain ⟨Q, rfl⟩ := hf_mem
    exact ⟨Q, fun u ↦ by
      simpa [sub_apply, Real.norm_eq_abs] using
        (ContinuousMap.norm_coe_le_norm (sensorEvalAlg X U Q - a q.1 q.2) u).trans_lt hdist⟩
  choose Q hQ using hpoly_approx
  let S : Finset X := Finset.univ.biUnion fun q : Fin d_v × Fin p₀ ↦
    ((Q q).support.biUnion Finsupp.support).image Prod.fst
  let m₀ : ℕ := S.card
  let eS : S ≃ Fin m₀ := S.equivFin
  let sensors₀ : Fin m₀ → EuclideanSpace ℝ (Fin d_x) := fun k ↦ (eS.symm k).val.val
  have hsensors₀ : ∀ k : Fin m₀, sensors₀ k ∈ X := fun k ↦ (eS.symm k).val.property
  let extU : U → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_u) :=
    fun u x ↦ @dite _ (x ∈ X) (Classical.propDecidable _) (fun hx ↦ u.val ⟨x, hx⟩) (fun _ ↦ 0)
  let encMap : U → EuclideanSpace ℝ (Fin (m₀ * d_u)) :=
    fun u ↦ WithLp.toLp 2 (sensorEncode sensors₀ (extU u))
  have henc_cont : Continuous encMap := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun q ↦ ?_)
    have hpt : (fun u : U ↦ sensorEncode sensors₀ (extU u) q) =
        fun u : U ↦ (u.val ⟨sensors₀ (finProdFinEquiv.symm q).1,
          hsensors₀ (finProdFinEquiv.symm q).1⟩) (finProdFinEquiv.symm q).2 := by
      ext u
      rw [sensorEncode_apply]
      dsimp [extU]
      simp only [hsensors₀, ↓reduceDIte]
    rw [hpt]
    exact (continuous_apply _).comp ((PiLp.continuous_ofLp 2 _).comp
      ((continuous_eval_const _).comp continuous_subtypeVal))
  let K_b : Set (EuclideanSpace ℝ (Fin (m₀ * d_u))) := Set.range encMap
  have hKb : IsCompact K_b := isCompact_range henc_cont
  let g_br : Fin d_v → Fin p₀ → EuclideanSpace ℝ (Fin (m₀ * d_u)) → ℝ :=
    fun i k v ↦ MvPolynomial.eval
      (fun p : X × Fin d_u ↦
        if hp : p.1 ∈ S then v.ofLp (finProdFinEquiv (eS ⟨p.1, hp⟩, p.2)) else 0)
      (Q (i, k))
  have hg_br_cont : ∀ i k, ContinuousOn (g_br i k) K_b := fun i k ↦ by
    refine Continuous.continuousOn ?_
    have hfun : g_br i k = fun v ↦ ∑ d ∈ (Q (i, k)).support, (Q (i, k)).coeff d *
        ∏ p ∈ d.support,
          (if hp : p.1 ∈ S then v.ofLp (finProdFinEquiv (eS ⟨p.1, hp⟩, p.2)) else 0) ^ d p := by
      ext v; exact MvPolynomial.eval_eq _ _
    rw [hfun]
    have hcoord_cont : ∀ p : X × Fin d_u, Continuous (fun v : EuclideanSpace ℝ (Fin (m₀ * d_u)) ↦
        if hp : p.1 ∈ S then v.ofLp (finProdFinEquiv (eS ⟨p.1, hp⟩, p.2)) else 0) := fun p ↦ by
      by_cases hp : p.1 ∈ S
      · simp only [hp, ↓reduceDIte]
        exact (continuous_apply _).comp (PiLp.continuous_ofLp 2 _)
      · simp only [hp, ↓reduceDIte]
        exact continuous_const
    fun_prop
  have hg_br_eval : ∀ (i : Fin d_v) (k : Fin p₀) (u : U),
      g_br i k (encMap u) = sensorEvalAlg X U (Q (i, k)) u := fun i k u ↦ by
    rw [sensorEvalAlg_apply]
    refine mvPolynomial_eval_congr_support fun d hd p hp ↦ ?_
    have hpS : p.1 ∈ S := Finset.mem_biUnion.mpr
      ⟨(i, k), Finset.mem_univ _, Finset.mem_image.mpr
        ⟨p, Finset.mem_biUnion.mpr ⟨d, hd, hp⟩, rfl⟩⟩
    simp only [hpS, ↓reduceDIte, encMap, sensorEncode_finProdFinEquiv]
    have hloc : sensors₀ (eS ⟨p.1, hpS⟩) = p.1.val := by
      dsimp [sensors₀]; rw [eS.symm_apply_apply]
    simp [extU, hloc, p.1.property]
  let f_tr : Fin d_v → Fin p₀ → EuclideanSpace ℝ (Fin d_y) → ℝ :=
    fun i k y ↦ if hy : y ∈ Y then b i k ⟨y, hy⟩ else 0
  have hf_tr_cont : ∀ i k, ContinuousOn (f_tr i k) Y := fun i k ↦ by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : Y.domRestrict (f_tr i k) = fun y : Y ↦ b i k y := by
      ext y; simp [f_tr]
    rw [hfun]
    exact (b i k).continuous
  obtain ⟨D₀, hDb, hDt, hD₀⟩ :=
    exists_singleHiddenLayer_deepONet_approx_separable hKb hY hg_br_cont hf_tr_cont
      hσ hnotpoly (ε := δ) hδ
  refine ⟨max 1 m₀, p₀, fun m p hm_star hp_star ↦ ?_⟩
  have hm₀ : m₀ ≤ m := (le_max_right 1 m₀).trans hm_star
  refine ⟨padSensorPoints x₀ sensors₀, (D₀.padSensors hm₀).padLatent hp_star,
    padSensorPoints_mem hx₀ hsensors₀, by simpa using hDb, by simpa using hDt, fun u y ↦ ?_⟩
  rw [DeepONet.padLatent_eval, DeepONet.padSensors_eval_sensorEncode]
  have hD₀_xy := hD₀ (encMap u) (Set.mem_range_self u) y.val y.property
  let mid : EuclideanSpace ℝ (Fin d_v) :=
    WithLp.toLp 2 (fun i : Fin d_v ↦ ∑ k : Fin p₀, g_br i k (encMap u) * f_tr i k y.val)
  have hcoord_tri : ∀ i : Fin d_v, |(G u y - mid) i| < 2 * δ := fun i ↦ by
    simp only [PiLp.sub_apply, mid]
    have h1 : |(G u y) i - ∑ k : Fin p₀, a i k u * b i k y| < δ := happrox_unif i u y
    have h2 : |∑ k : Fin p₀, a i k u * b i k y -
        ∑ k : Fin p₀, g_br i k (encMap u) * f_tr i k y.val| < δ := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ k : Fin p₀,
          |a i k u * b i k y - g_br i k (encMap u) * f_tr i k y.val| < δ / (p₀ : ℝ) := fun k ↦ by
        rw [hg_br_eval i k u]
        have hf_eq : f_tr i k y.val = b i k y := by simp [f_tr, y.property]
        rw [hf_eq, ← sub_mul, abs_mul, abs_sub_comm (a i k u)]
        calc
          |sensorEvalAlg X U (Q (i, k)) u - a i k u| * |b i k y|
            ≤ |sensorEvalAlg X U (Q (i, k)) u - a i k u| * M_b :=
              mul_le_mul_of_nonneg_left (hMb i k y) (abs_nonneg _)
          _ < δ_a * M_b := mul_lt_mul_of_pos_right (hQ (i, k) u) (by positivity)
          _ = δ / (p₀ : ℝ) := by dsimp [δ_a]; field_simp [show M_b ≠ 0 by positivity]
      have : Nonempty (Fin p₀) := ⟨⟨0, hp₀_pos⟩⟩
      exact (Finset.abs_sum_le_sum_abs _ _).trans_lt
        ((Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ hterm k).trans_eq
          (by simp [mul_div_cancel₀ _ hp₀_real.ne']))
    calc
      |(G u y) i - ∑ k : Fin p₀, g_br i k (encMap u) * f_tr i k y.val|
        ≤ |(G u y) i - ∑ k : Fin p₀, a i k u * b i k y| +
          |∑ k : Fin p₀, a i k u * b i k y -
            ∑ k : Fin p₀, g_br i k (encMap u) * f_tr i k y.val| := by
          simpa [sub_add_sub_cancel] using abs_add_le
            ((G u y) i - ∑ k : Fin p₀, a i k u * b i k y)
            (∑ k : Fin p₀, a i k u * b i k y -
              ∑ k : Fin p₀, g_br i k (encMap u) * f_tr i k y.val)
      _ < δ + δ := add_lt_add h1 h2
      _ = 2 * δ := by ring
  have htri : ‖G u y - mid‖ < (d_v : ℝ) * (2 * δ) :=
    euclid_norm_lt_of_coord_lt hdv_pos (by positivity) hcoord_tri
  have henc_ofLp : (encMap u).ofLp = sensorEncode sensors₀ (extU u) := rfl
  rw [henc_ofLp] at hD₀_xy
  have hsum_le : ‖G u y - D₀.eval σ (sensorEncode sensors₀ (extU u)) y.val‖ ≤
      ‖G u y - mid‖ + ‖D₀.eval σ (sensorEncode sensors₀ (extU u)) y.val - mid‖ := by
    calc
      ‖G u y - D₀.eval σ (sensorEncode sensors₀ (extU u)) y.val‖
        = ‖(G u y - mid) - (D₀.eval σ (sensorEncode sensors₀ (extU u)) y.val - mid)‖ := by abel_nf
      _ ≤ _ := norm_sub_le _ _
  have hfin : (d_v : ℝ) * (2 * δ) + δ ≤ ε := by
    dsimp [δ]
    have h1 : (1 : ℝ) ≤ (d_v : ℝ) := by exact_mod_cast hdv_pos
    calc
      (d_v : ℝ) * (2 * (ε / (3 * (d_v : ℝ)))) + ε / (3 * (d_v : ℝ))
        = (2 * ε) / 3 + ε / (3 * (d_v : ℝ)) := by field_simp [hdv_real.ne']
      _ ≤ (2 * ε) / 3 + ε / 3 := by gcongr; linarith
      _ = ε := by ring
  exact (hsum_le.trans_lt (add_lt_add htri hD₀_xy)).trans_le hfin

/-- Scalar specialization of the DeepONet Universal Approximation Theorem (`d_u = 1`, `d_v = 1`),
using `scalarSensorEncode` and `DeepONet.evalScalar`. -/
theorem exists_deepONet_scalar_approx_compact
    {d_x d_y : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d_x))} (hX : IsCompact X) (hX_ne : X.Nonempty)
    {Y : Set (EuclideanSpace ℝ (Fin d_y))} (hY : IsCompact Y)
    {U : Set C(X, ℝ)} (hU : IsCompact U)
    (G : C(U, C(Y, ℝ)))
    {σ : ℝ → ℝ} (hσ : Continuous σ) (hnotpoly : ¬ NeuralNetwork.IsPolynomialFun σ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ mStar pStar : ℕ, ∀ m p : ℕ, mStar ≤ m → pStar ≤ p →
      ∃ (sensors : Fin m → EuclideanSpace ℝ (Fin d_x))
        (D : DeepONet m d_y 1 p),
        (∀ j, sensors j ∈ X) ∧ D.branch.length = 2 ∧ D.trunk.length = 2 ∧
        ∀ (u : U) (y : Y),
          |G u y - D.evalScalar σ
            (scalarSensorEncode sensors (fun x ↦ @dite _ (x ∈ X) (Classical.propDecidable _)
              (fun hx ↦ u.val ⟨x, hx⟩) (fun _ ↦ 0)))
            y.val| < ε := by
  have : CompactSpace Y := isCompact_iff_compactSpace.mp hY
  let toVec : ℝ → EuclideanSpace ℝ (Fin 1) := fun r ↦ WithLp.toLp 2 (fun _ ↦ r)
  let ofVec : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦ v.ofLp 0
  have htoVec : Continuous toVec :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id)
  have hofVec : Continuous ofVec :=
    (continuous_apply (0 : Fin 1)).comp (PiLp.continuous_ofLp 2 _)
  let liftU : C(X, ℝ) → C(X, EuclideanSpace ℝ (Fin 1)) :=
      fun u ↦ ⟨toVec ∘ u, htoVec.comp u.continuous_toFun⟩
  let dropU : C(X, EuclideanSpace ℝ (Fin 1)) → C(X, ℝ) :=
      fun u ↦ ⟨ofVec ∘ u, hofVec.comp u.continuous_toFun⟩
  have hdrop_lift : ∀ u : C(X, ℝ), dropU (liftU u) = u := fun u ↦ by
    ext x; simp [dropU, liftU, ofVec, toVec]
  let U_vec : Set C(X, EuclideanSpace ℝ (Fin 1)) := liftU '' U
  have hU_vec : IsCompact U_vec :=
    hU.image (ContinuousMap.continuous_postcomp ⟨toVec, htoVec⟩)
  have hmem_U : ∀ u : U_vec, dropU u.val ∈ U := by
    rintro ⟨_, ⟨u, hu, rfl⟩⟩; rwa [hdrop_lift]
  let toU : C(U_vec, U) := ⟨fun u ↦ ⟨dropU u.val, hmem_U u⟩,
    ((ContinuousMap.continuous_postcomp ⟨ofVec, hofVec⟩).comp
      continuous_subtypeVal).subtype_mk _⟩
  let G_vec : C(U_vec, C(Y, EuclideanSpace ℝ (Fin 1))) :=
    ⟨fun u ↦ ⟨fun y ↦ toVec (G (toU u) y), htoVec.comp (G (toU u)).continuous_toFun⟩,
      ContinuousMap.continuous_of_continuous_uncurry _
        (htoVec.comp ((ContinuousMap.continuous_uncurry_of_continuous G).comp
          (toU.continuous_toFun.prodMap continuous_id)))⟩
  obtain ⟨mStar, pStar, happrox⟩ :=
    exists_deepONet_approx_compact hX hX_ne hY hU_vec G_vec hσ hnotpoly hε
  refine ⟨mStar, pStar, fun m p hm hp ↦ ?_⟩
  obtain ⟨sensors, D', hsens, hbr, htr, hD'⟩ := happrox m p hm hp
  let D : DeepONet m d_y 1 p :=
    ⟨D'.branch, D'.trunk, D'.branch_inDim.trans (Nat.mul_one m), D'.trunk_inDim,
      D'.branch_outDim, D'.trunk_outDim⟩
  refine ⟨sensors, D, hsens, hbr, htr, fun u y ↦ ?_⟩
  let u_vec : U_vec := ⟨liftU u.val, ⟨u.val, u.property, rfl⟩⟩
  have hG_eq : G_vec u_vec y 0 = G u y := by
    have htoU : toU u_vec = u := Subtype.ext (hdrop_lift u.val)
    simp [G_vec, htoU, toVec]
  have henc_eq :
      D'.eval σ (sensorEncode sensors (fun x ↦ @dite _ (x ∈ X) (Classical.propDecidable _)
        (fun hx ↦ u_vec.val ⟨x, hx⟩) (fun _ ↦ 0))) y.val 0 =
      D.evalScalar σ
        (scalarSensorEncode sensors (fun x ↦ @dite _ (x ∈ X) (Classical.propDecidable _)
          (fun hx ↦ u.val ⟨x, hx⟩) (fun _ ↦ 0))) y.val := by
    rw [DeepONet.evalScalar_eq_eval_zero, DeepONet.eval_apply, DeepONet.eval_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcv := castVec_sensorEncode_one sensors
      (fun x ↦ @dite _ (x ∈ X) (Classical.propDecidable _)
        (fun hx ↦ u_vec.val ⟨x, hx⟩) (fun _ ↦ 0))
    have hfx : (fun x ↦ (@dite _ (x ∈ X) (Classical.propDecidable _)
          (fun hx ↦ u_vec.val ⟨x, hx⟩) (fun _ ↦ 0)) 0) =
        fun x ↦ @dite _ (x ∈ X) (Classical.propDecidable _)
          (fun hx ↦ u.val ⟨x, hx⟩) (fun _ ↦ 0) := by
      ext x
      by_cases hx : x ∈ X <;> simp [hx, u_vec, liftU, toVec]
    rw [hfx] at hcv
    have hbr_vec :
        NeuralNetwork.castVec D'.branch_inDim
          (sensorEncode sensors (fun x ↦ @dite _ (x ∈ X) (Classical.propDecidable _)
            (fun hx ↦ u_vec.val ⟨x, hx⟩) (fun _ ↦ 0))) =
        NeuralNetwork.castVec D.branch_inDim
          (scalarSensorEncode sensors (fun x ↦ @dite _ (x ∈ X) (Classical.propDecidable _)
            (fun hx ↦ u.val ⟨x, hx⟩) (fun _ ↦ 0))) := by
      ext k
      have hcvk := congrFun hcv (k.cast (D'.branch_inDim.trans (Nat.mul_one m)))
      simpa [NeuralNetwork.castVec_apply] using hcvk
    have hbr_eq : D'.branchEval σ
        (sensorEncode sensors (fun x ↦ @dite _ (x ∈ X) (Classical.propDecidable _)
          (fun hx ↦ u_vec.val ⟨x, hx⟩) (fun _ ↦ 0)))
        (finProdFinEquiv ((0 : Fin 1), j)) =
        D.branchEval σ
          (scalarSensorEncode sensors (fun x ↦ @dite _ (x ∈ X) (Classical.propDecidable _)
            (fun hx ↦ u.val ⟨x, hx⟩) (fun _ ↦ 0)))
          (finProdFinEquiv ((0 : Fin 1), j)) := by
      simp only [DeepONet.branchEval_def, NeuralNetwork.ANN.realizeAt_apply, D]
      rw [hbr_vec]
    rw [hbr_eq]
    rfl
  rw [← hG_eq, ← henc_eq]
  exact (PiLp.norm_apply_le _ (0 : Fin 1)).trans_lt (hD' u_vec y)

end DeepONetUniversal

/-! ### 3. Non-Vacuity Witness -/

section Witness

/-- Concrete non-vacuity witness for `exists_deepONet_approx_compact`: a nonconstant continuous
nonlinear operator `G(u)(y) = u(y) + y^2` on `[0, 1] ⊆ ℝ¹` is uniformly approximated within `1 / 4`
by a single-hidden-layer `Real.tanh` DeepONet (`branch.length = 2`, `trunk.length = 2`) with
sensors in `[0, 1]`. -/
theorem exists_deepONet_approx_witness :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 1))) (U : Set C(X, EuclideanSpace ℝ (Fin 1)))
      (G : C(U, C(X, EuclideanSpace ℝ (Fin 1))))
      (m : ℕ) (p : ℕ) (sensors : Fin m → EuclideanSpace ℝ (Fin 1))
      (D : DeepONet (m * 1) 1 1 p) (u₀ u₁ : U) (y₀ y₁ : X),
      IsCompact X ∧ X.Nonempty ∧ IsCompact U ∧ G u₀ y₀ ≠ G u₁ y₁ ∧
      (∀ j, sensors j ∈ X) ∧ D.branch.length = 2 ∧ D.trunk.length = 2 ∧
      ∀ (u : U) (y : X),
        ‖G u y - D.eval Real.tanh
          (sensorEncode sensors (fun x ↦ @dite _ (x ∈ X) (Classical.propDecidable _)
            (fun hx ↦ u.val ⟨x, hx⟩) (fun _ ↦ 0))) y.val‖ < 1 / 4 := by
  let emb : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ ↦ t)
  have hemb : Continuous emb :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id)
  let X : Set (EuclideanSpace ℝ (Fin 1)) := emb '' Set.Icc 0 1
  have hX : IsCompact X := isCompact_Icc.image hemb
  have h0X : emb 0 ∈ X := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have h1X : emb 1 ∈ X := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hX_ne : X.Nonempty := ⟨emb 0, h0X⟩
  let liftC : ℝ → C(X, EuclideanSpace ℝ (Fin 1)) := fun c ↦ ContinuousMap.const X (emb c)
  let U : Set C(X, EuclideanSpace ℝ (Fin 1)) := liftC '' Set.Icc 0 1
  have hU : IsCompact U := isCompact_Icc.image (ContinuousMap.const'.continuous.comp hemb)
  let u₀ : U := ⟨liftC 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  let u₁ : U := ⟨liftC 1, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩⟩
  let y₀ : X := ⟨emb 0, h0X⟩
  let y₁ : X := ⟨emb 1, h1X⟩
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX
  let G : C(U, C(X, EuclideanSpace ℝ (Fin 1))) :=
    ⟨fun u ↦ ⟨fun y ↦ u.val y + emb ((y.val 0) ^ 2), by fun_prop⟩,
      ContinuousMap.continuous_of_continuous_uncurry _
        ((continuous_eval.comp (continuous_subtypeVal.prodMap continuous_id)).add
          (hemb.comp (((continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp
            (continuous_subtypeVal.comp continuous_snd))).pow 2)))⟩
  have hne : G u₀ y₀ ≠ G u₁ y₁ := by
    intro h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simp [G, u₀, u₁, y₀, y₁, liftC, emb] at h0
    norm_num at h0
  obtain ⟨mStar, pStar, happrox⟩ :=
    exists_deepONet_approx_compact hX hX_ne hX hU G
      (NeuralNetwork.contDiff_tanh (k := 0)).continuous NeuralNetwork.not_isPolynomialFun_tanh
      (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨sensors, D, hsens, hbr, htr, hD⟩ := happrox mStar pStar le_rfl le_rfl
  exact ⟨X, U, G, mStar, pStar, sensors, D, u₀, u₁, y₀, y₁, hX, hX_ne, hU, hne,
    hsens, hbr, htr, hD⟩

end Witness

end DeepOperator
