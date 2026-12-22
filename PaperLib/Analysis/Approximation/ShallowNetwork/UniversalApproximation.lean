module

public import PaperLib.Analysis.Approximation.ShallowNetwork.Basic
public import PaperLib.Analysis.Approximation.OperatorApproximation.TauberWiener
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

import PaperLib.Analysis.Approximation.LeshnoNetwork.UniversalApprox
import PaperLib.NumericalAnalysis.Approximation.Lagrange
import Mathlib.Topology.Order.ProjIcc

/-!
# Continuous Non-Polynomial Universal Approximation for Shallow and Single-Hidden-Layer Networks

Proves the Leshno–Lin–Pinkus–Schocken theorem (Leshno, Lin, Pinkus, and Schocken, *Neural
Networks* 6 (1993), 861–867; Pinkus, *Acta Numerica* 8 (1999), 143–195) under standard Lean
axioms: a continuous scalar activation `g : ℝ → ℝ` is Tauber–Wiener if and only if it does not
coincide globally on `ℝ` with any polynomial `P : ℝ[X]`. Both the univariate Tauber–Wiener
characterization and the scalar shallow-network density theorem factor directly onto the canonical
Leshno–Lin–Pinkus–Schocken theorem in
`PaperLib.Analysis.Approximation.LeshnoNetwork.UniversalApprox`.

We then specialize this compact `C(K)` density theorem to scalar `ShallowNetwork.eval` networks
and lift it coordinatewise to vector-valued single-hidden-layer architectures
`ShallowNetwork.singleHiddenLayerSpec` realized via `TauCeti.Neuromanifold.MLPSpec.realize`,
together with `C(K, EuclideanSpace ℝ (Fin d_out))` density, a concrete multi-output `Real.relu`
example on the closed unit disk of `ℝ²`, and polynomial non-density sharpness on `[0, 1]`.

## Main declarations

* Continuous non-polynomial Tauber–Wiener equivalence (`Real`):
  `Real.isTauberWiener_of_continuous_not_polynomial`,
  `Real.isTauberWiener_iff_not_polynomial_of_continuous`, `Real.not_polynomial_relu`.
* Scalar shallow-network and vector-valued single-hidden-layer MLP universal approximation
  (`ShallowNetwork`): `ShallowNetwork.exists_eval_sub_lt_of_continuous_not_polynomial`,
  `ShallowNetwork.singleHiddenLayerSpec`, `ShallowNetwork.singleHiddenLayerSpec_def`,
  `ShallowNetwork.singleHiddenLayerSpec_width`,
  `ShallowNetwork.singleHiddenLayerSpec_activation`,
  `ShallowNetwork.exists_mlp_realize_sub_lt_of_continuous_not_polynomial`,
  `ShallowNetwork.dense_mlp_realize_of_continuous_not_polynomial`.
* Sharpness obstruction and concrete example (`ShallowNetwork`):
  `ShallowNetwork.not_dense_mlp_realize_polynomial`,
  `ShallowNetwork.exists_relu_mlp_realize_fin2`.

## References

* Alexander Schuett, *Application of Stochastic Control Algorithms for the Improvement of the
  Electron Injection Efficiency of BESSY II*, arXiv:2405.08824 (2024) (source licensed under CC
  BY 4.0).
-/

public section
noncomputable section

open Filter Matrix MeasureTheory Metric Set Topology
open scoped InnerProductSpace Polynomial

/-! ### 1. Leshno–Lin–Pinkus–Schocken Theorem for Continuous Scalar Activations -/

namespace Real

/-- **Leshno–Lin–Pinkus–Schocken sufficiency for continuous scalar activations**: every
continuous function `g : ℝ → ℝ` that does not coincide globally on `ℝ` with any polynomial
`P : ℝ[X]` is Tauber–Wiener (`PaperLib.Real.IsTauberWiener g`). -/
theorem isTauberWiener_of_continuous_not_polynomial {g : ℝ → ℝ} (hg : Continuous g)
    (hnp : ∀ P : ℝ[X], ∃ t : ℝ, g t ≠ P.eval t) : PaperLib.Real.IsTauberWiener g := by
  rw [PaperLib.Real.isTauberWiener_def]
  intro a b hab f ε hε
  let emb : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 ![t]
  have hemb_cont : Continuous emb :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by fin_cases i; exact continuous_id)
  let K : Set (EuclideanSpace ℝ (Fin 1)) := emb '' Set.Icc a b
  have hK : IsCompact K := isCompact_Icc.image hemb_cont
  let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ f (Set.projIcc a b hab (x.ofLp 0))
  have hF : Continuous F :=
    f.continuous.comp
      (continuous_projIcc.comp ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)))
  have hnp' : ∀ P : ℝ[X], g ≠ P.eval := fun P hP ↦
    let ⟨t, ht⟩ := hnp P
    ht (congrFun hP t)
  obtain ⟨N, P, hP⟩ := ShallowNetwork.exists_eval_sub_lt_of_continuous hg hnp' hK hF hε
  refine ⟨N, P.weights, fun i ↦ (P.dirs i).ofLp 0, P.biases, fun x ↦ ?_⟩
  have hmem : emb (x : ℝ) ∈ K := ⟨x.val, x.property, rfl⟩
  have hFx : F (emb (x : ℝ)) = f x := by
    change f (Set.projIcc a b hab ((emb (x : ℝ)).ofLp 0)) = f x
    have h0 : (emb (x : ℝ)).ofLp 0 = x.val := rfl
    rw [h0, Set.projIcc_of_mem hab x.property]
  have hev : ShallowNetwork.eval g P (emb (x : ℝ)) =
      PaperLib.Real.ridgeComb g P.weights (fun i ↦ (P.dirs i).ofLp 0) P.biases (x : ℝ) := by
    simp only [ShallowNetwork.eval_def, ShallowNetwork.ridgeAtom_def,
      PaperLib.Real.ridgeComb_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2
    simp [emb, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  rw [abs_sub_comm, ← hFx, ← hev]
  exact hP (emb (x : ℝ)) hmem

/-- **Leshno–Lin–Pinkus–Schocken theorem for continuous activations**: for a continuous function
`g : ℝ → ℝ`, `PaperLib.Real.IsTauberWiener g` holds if and only if `g` does not coincide on `ℝ`
with any polynomial `P : ℝ[X]`. -/
theorem isTauberWiener_iff_not_polynomial_of_continuous {g : ℝ → ℝ} (hg : Continuous g) :
    PaperLib.Real.IsTauberWiener g ↔ ∀ P : ℝ[X], ∃ t : ℝ, g t ≠ P.eval t := by
  refine ⟨fun hTW P ↦ ?_, isTauberWiener_of_continuous_not_polynomial hg⟩
  by_contra hpoly
  push Not at hpoly
  have heq : g = fun t ↦ P.eval t := funext hpoly
  exact PaperLib.Polynomial.not_isTauberWiener_eval P (heq ▸ hTW)

/-- The rectified linear unit `Real.relu` does not coincide globally on `ℝ` with any polynomial
`P : ℝ[X]`. -/
theorem not_polynomial_relu : ∀ P : ℝ[X], ∃ t : ℝ, relu t ≠ P.eval t :=
  (isTauberWiener_iff_not_polynomial_of_continuous continuous_relu).mp
    PaperLib.Real.isTauberWiener_relu

end Real

/-! ### 2. Shallow Network and Single-Hidden-Layer `MLPSpec` Universal Approximation -/

namespace ShallowNetwork

/-- **Scalar shallow-network universal approximation for continuous non-polynomial activations**:
for any continuous non-polynomial activation `ψ : ℝ → ℝ`, compact set
`K ⊆ EuclideanSpace ℝ (Fin d)`, `f : EuclideanSpace ℝ (Fin d) → ℝ` continuous on `K`, and
`0 < ε`, there exists a positive-width shallow network `P : Params d M` (`0 < M`) such that
`|eval ψ P x - f x| < ε` for every `x ∈ K`. -/
theorem exists_eval_sub_lt_of_continuous_not_polynomial {d : ℕ} {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (hnp : ∀ P : ℝ[X], ∃ t : ℝ, ψ t ≠ P.eval t)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (_ : 0 < M) (P : Params d M), ∀ x ∈ K, |eval ψ P x - f x| < ε := by
  have hnp' : ∀ P : ℝ[X], ψ ≠ P.eval := fun P hP ↦
    let ⟨t, ht⟩ := hnp P
    ht (congrFun hP t)
  obtain ⟨M, P, hP⟩ := exists_eval_sub_lt_of_continuousOn hψ hnp' hK hf hε
  refine ⟨max M 1, Nat.lt_of_lt_of_le Nat.one_pos (le_max_right M 1), P.pad (max M 1),
    fun x hx ↦ ?_⟩
  rw [eval_pad ψ P (le_max_left M 1) x]
  exact hP x hx

/-- Canonical depth-`2` (single-hidden-layer) architecture specification
`TauCeti.Neuromanifold.MLPSpec ℝ 2` with input dimension `d_in`, hidden width `width`, output
dimension `d_out`, and hidden activation `ψ`. -/
@[expose] def singleHiddenLayerSpec (d_in width d_out : ℕ) (ψ : ℝ → ℝ) :
    TauCeti.Neuromanifold.MLPSpec ℝ 2 :=
  ⟨![d_in, width, d_out], fun _ ↦ ψ⟩

/-- Definitional equation for `ShallowNetwork.singleHiddenLayerSpec`. -/
theorem singleHiddenLayerSpec_def (d_in width d_out : ℕ) (ψ : ℝ → ℝ) :
    singleHiddenLayerSpec d_in width d_out ψ = ⟨![d_in, width, d_out], fun _ ↦ ψ⟩ := rfl

@[simp, grind =]
theorem singleHiddenLayerSpec_width (d_in width d_out : ℕ) (ψ : ℝ → ℝ) :
    (singleHiddenLayerSpec d_in width d_out ψ).width = ![d_in, width, d_out] := rfl

@[simp, grind =]
theorem singleHiddenLayerSpec_activation (d_in width d_out : ℕ) (ψ : ℝ → ℝ) (j : Fin 1) :
    (singleHiddenLayerSpec d_in width d_out ψ).activation j = ψ := rfl

private lemma singleHiddenLayerSpec_realize_apply {d_in M d_out : ℕ} {ψ : ℝ → ℝ}
    (θ : (singleHiddenLayerSpec d_in M d_out ψ).Parameters) (x : Fin d_in → ℝ)
    (j : Fin d_out) :
    (singleHiddenLayerSpec d_in M d_out ψ).realize θ x j =
      ∑ k : Fin M, (θ 1).1 j k * ψ (∑ l : Fin d_in, (θ 0).1 k l * x l + (θ 0).2 k) +
        (θ 1).2 j := by
  have hact : (singleHiddenLayerSpec d_in M d_out ψ).layerActivation (0 : Fin 2) = ψ :=
    (singleHiddenLayerSpec d_in M d_out ψ).layerActivation_castSucc (0 : Fin 1)
  have hpref0 : (singleHiddenLayerSpec d_in M d_out ψ).evalPrefix θ x (0 : Fin 2).castSucc = x :=
    (singleHiddenLayerSpec d_in M d_out ψ).evalPrefix_zero θ x
  have hpref1 : (singleHiddenLayerSpec d_in M d_out ψ).evalPrefix θ x (Fin.last 1).castSucc =
      fun k : Fin M ↦ ψ (((θ 0).1 *ᵥ x) k + (θ 0).2 k) := by
    ext k
    have hs := congr_fun ((singleHiddenLayerSpec d_in M d_out ψ).evalPrefix_succ θ x 0) k
    exact hs.trans (by
      change (singleHiddenLayerSpec d_in M d_out ψ).layerActivation 0
        (((θ 0).1 *ᵥ (singleHiddenLayerSpec d_in M d_out ψ).evalPrefix θ x (0 : Fin 2).castSucc)
          k + (θ 0).2 k) = _
      rw [hact, hpref0])
  have hr := congr_fun ((singleHiddenLayerSpec d_in M d_out ψ).realize_succ θ x) j
  exact hr.trans (by
    change (((θ 1).1 *ᵥ (singleHiddenLayerSpec d_in M d_out ψ).evalPrefix θ x
      (Fin.last 1).castSucc) j + (θ 1).2 j) = _
    rw [hpref1]
    simp only [Matrix.mulVec, dotProduct]
    rfl)

private lemma continuous_singleHiddenLayerSpec_realize {d_in M d_out : ℕ} {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (θ : (singleHiddenLayerSpec d_in M d_out ψ).Parameters) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d_in) ↦
      (WithLp.toLp 2 ((singleHiddenLayerSpec d_in M d_out ψ).realize θ (WithLp.ofLp x)) :
        EuclideanSpace ℝ (Fin d_out))) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
  have heq : (fun x : EuclideanSpace ℝ (Fin d_in) ↦
      (singleHiddenLayerSpec d_in M d_out ψ).realize θ (WithLp.ofLp x) j) =
      fun x : EuclideanSpace ℝ (Fin d_in) ↦
        ∑ k : Fin M, (θ 1).1 j k *
          ψ (∑ l : Fin d_in, (θ 0).1 k l * x.ofLp l + (θ 0).2 k) + (θ 1).2 j :=
    funext fun x ↦ singleHiddenLayerSpec_realize_apply θ (WithLp.ofLp x) j
  rw [heq]
  refine (continuous_finsetSum Finset.univ fun k _ ↦ continuous_const.mul ?_).add
    continuous_const
  refine hψ.comp ((continuous_finsetSum Finset.univ fun l _ ↦ ?_).add continuous_const)
  exact continuous_const.mul ((continuous_apply l).comp (PiLp.continuous_ofLp 2 _))

/-- **Vector-valued single-hidden-layer MLP universal approximation**: for any continuous
non-polynomial scalar activation `ψ : ℝ → ℝ`, compact set `K ⊆ EuclideanSpace ℝ (Fin d_in)`,
continuous map `f : C(K, EuclideanSpace ℝ (Fin d_out))`, and tolerance `0 < ε`, there exist a
positive hidden width `0 < M` and parameters `θ : (singleHiddenLayerSpec d_in M d_out ψ).Parameters`
such that both every pointwise Euclidean error and the uniform `sSup` error on `K` are strictly
less than `ε`. -/
theorem exists_mlp_realize_sub_lt_of_continuous_not_polynomial {d_in d_out : ℕ} {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (hnp : ∀ P : ℝ[X], ∃ t : ℝ, ψ t ≠ P.eval t)
    {K : Set (EuclideanSpace ℝ (Fin d_in))} (hK : IsCompact K)
    (f : C(K, EuclideanSpace ℝ (Fin d_out))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (_ : 0 < M) (θ : (singleHiddenLayerSpec d_in M d_out ψ).Parameters),
      (∀ x : K,
        ‖(WithLp.toLp 2 ((singleHiddenLayerSpec d_in M d_out ψ).realize θ
          (WithLp.ofLp (x : EuclideanSpace ℝ (Fin d_in)))) :
            EuclideanSpace ℝ (Fin d_out)) - f x‖ < ε) ∧
      BddAbove (Set.range fun x : K ↦
        ‖(WithLp.toLp 2 ((singleHiddenLayerSpec d_in M d_out ψ).realize θ
          (WithLp.ofLp (x : EuclideanSpace ℝ (Fin d_in)))) :
            EuclideanSpace ℝ (Fin d_out)) - f x‖) ∧
      sSup (Set.range fun x : K ↦
        ‖(WithLp.toLp 2 ((singleHiddenLayerSpec d_in M d_out ψ).realize θ
          (WithLp.ofLp (x : EuclideanSpace ℝ (Fin d_in)))) :
            EuclideanSpace ℝ (Fin d_out)) - f x‖) < ε := by
  classical
  rcases Nat.eq_zero_or_pos d_out with rfl | hd_out
  · refine ⟨1, Nat.one_pos, 0,
      PaperLib.Real.forall_lt_and_sSup_range_lt_of_forall_lt_half hε fun x ↦ ?_⟩
    have hzero : (WithLp.toLp 2 ((singleHiddenLayerSpec d_in 1 0 ψ).realize 0
        (WithLp.ofLp (x : EuclideanSpace ℝ (Fin d_in)))) :
          EuclideanSpace ℝ (Fin 0)) - f x = 0 := by
      ext j; exact Fin.elim0 j
    rw [hzero, norm_zero]
    exact half_pos hε
  · let η : ℝ := (ε / 2) / ((d_out : ℝ) + 1)
    have hη_pos : 0 < η := div_pos (half_pos hε) (by positivity)
    have hcoord (j : Fin d_out) :
        ∃ (M_j : ℕ) (_ : 0 < M_j) (P_j : Params d_in M_j),
          ∀ x : K, |eval ψ P_j (x : EuclideanSpace ℝ (Fin d_in)) - (f x).ofLp j| < η := by
      let fj : C(K, ℝ) :=
        ⟨fun x : K ↦ (f x).ofLp j,
          (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp f.continuous)⟩
      obtain ⟨M_j, hM_j, c, θ_j, dirs, hpt, -, -⟩ :=
        (Real.isTauberWiener_of_continuous_not_polynomial hψ hnp)
          |>.exists_euclidean_ridge_approx hK fj hη_pos
      refine ⟨M_j, hM_j, ⟨c, dirs, θ_j⟩, fun x ↦ ?_⟩
      rw [abs_sub_comm, eval_def]
      simpa only [fj, ContinuousMap.coe_mk, ridgeAtom_def] using hpt x
    choose M_coord hM_coord P_coord hP_coord using hcoord
    let M_max : ℕ := Finset.univ.sup M_coord
    let j₀ : Fin d_out := ⟨0, hd_out⟩
    have hM_max_pos : 0 < M_max :=
      (hM_coord j₀).trans_le (Finset.le_sup (Finset.mem_univ j₀))
    let P_pad : (j : Fin d_out) → Params d_in M_max :=
      fun j ↦ (P_coord j).pad M_max
    let M : ℕ := d_out * M_max
    have hM_pos : 0 < M := Nat.mul_pos hd_out hM_max_pos
    let e : Fin d_out × Fin M_max ≃ Fin M := finProdFinEquiv
    let W₁ : Matrix (Fin M) (Fin d_in) ℝ :=
      Matrix.of fun k l ↦ ((P_pad (e.symm k).1).dirs (e.symm k).2).ofLp l
    let b₁ : Fin M → ℝ := fun k ↦ (P_pad (e.symm k).1).biases (e.symm k).2
    let W₂ : Matrix (Fin d_out) (Fin M) ℝ :=
      Matrix.of fun j k ↦ if (e.symm k).1 = j then (P_pad j).weights (e.symm k).2 else 0
    let θ : (singleHiddenLayerSpec d_in M d_out ψ).Parameters :=
      Fin.cons (W₁, b₁) (Fin.cons (W₂, 0) fun i ↦ Fin.elim0 i)
    refine ⟨M, hM_pos, θ,
      PaperLib.Real.forall_lt_and_sSup_range_lt_of_forall_lt_half hε fun x ↦ ?_⟩
    have hrealize_eq (j : Fin d_out) :
        (singleHiddenLayerSpec d_in M d_out ψ).realize θ
          (WithLp.ofLp (x : EuclideanSpace ℝ (Fin d_in))) j =
          eval ψ (P_coord j) (x : EuclideanSpace ℝ (Fin d_in)) := by
      rw [singleHiddenLayerSpec_realize_apply]
      change (∑ k : Fin M,
          W₂ j k * ψ (∑ l : Fin d_in, W₁ k l * x.val.ofLp l + b₁ k)) + 0 = _
      rw [add_zero, ← e.sum_comp, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply, W₁, W₂, b₁, Matrix.of_apply]
      rw [Finset.sum_eq_single j]
      · have heval_pad : eval ψ (P_pad j) (x : EuclideanSpace ℝ (Fin d_in)) =
            eval ψ (P_coord j) (x : EuclideanSpace ℝ (Fin d_in)) :=
          eval_pad ψ (P_coord j) (Finset.le_sup (Finset.mem_univ j)) _
        rw [← heval_pad, eval_def]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [↓reduceIte, ridgeAtom_def]
        congr 2
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      · intro j' _ hj'
        exact Finset.sum_eq_zero fun r _ ↦ by simp [hj']
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [EuclideanSpace.norm_eq]
    have hsum_le :
        ∑ j : Fin d_out,
          ‖((WithLp.toLp 2 ((singleHiddenLayerSpec d_in M d_out ψ).realize θ
              (WithLp.ofLp (x : EuclideanSpace ℝ (Fin d_in)))) :
                EuclideanSpace ℝ (Fin d_out)) - f x).ofLp j‖ ^ 2 ≤
          (d_out : ℝ) * η ^ 2 := by
      calc ∑ j : Fin d_out,
            ‖((WithLp.toLp 2 ((singleHiddenLayerSpec d_in M d_out ψ).realize θ
                (WithLp.ofLp (x : EuclideanSpace ℝ (Fin d_in)))) :
                  EuclideanSpace ℝ (Fin d_out)) - f x).ofLp j‖ ^ 2
          ≤ ∑ _j : Fin d_out, η ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hsub : ((WithLp.toLp 2 ((singleHiddenLayerSpec d_in M d_out ψ).realize θ
                (WithLp.ofLp (x : EuclideanSpace ℝ (Fin d_in)))) :
                  EuclideanSpace ℝ (Fin d_out)) - f x).ofLp j =
                (singleHiddenLayerSpec d_in M d_out ψ).realize θ
                  (WithLp.ofLp (x : EuclideanSpace ℝ (Fin d_in))) j - (f x).ofLp j := rfl
            have herr : ‖((WithLp.toLp 2 ((singleHiddenLayerSpec d_in M d_out ψ).realize θ
                (WithLp.ofLp (x : EuclideanSpace ℝ (Fin d_in)))) :
                  EuclideanSpace ℝ (Fin d_out)) - f x).ofLp j‖ ≤ η := by
              rw [hsub, Real.norm_eq_abs, hrealize_eq j]
              exact (hP_coord j x).le
            exact pow_le_pow_left₀ (norm_nonneg _) herr 2
        _ = (d_out : ℝ) * η ^ 2 := by simp
    have hsum_lt : (d_out : ℝ) * η ^ 2 < (ε / 2) ^ 2 := by
      have hd_lt : (d_out : ℝ) < ((d_out : ℝ) + 1) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) d_out]
      calc (d_out : ℝ) * η ^ 2
          < ((d_out : ℝ) + 1) ^ 2 * η ^ 2 :=
            mul_lt_mul_of_pos_right hd_lt (sq_pos_of_pos hη_pos)
        _ = (((d_out : ℝ) + 1) * η) ^ 2 := by ring
        _ = (ε / 2) ^ 2 := by
            have hne : (d_out : ℝ) + 1 ≠ 0 := by positivity
            exact congrArg (· ^ 2) (mul_div_cancel₀ (ε / 2) hne)
    exact (Real.sqrt_lt' (half_pos hε)).mpr (hsum_le.trans_lt hsum_lt)

/-- **Density of single-hidden-layer MLP realizations in `C(K, EuclideanSpace ℝ (Fin d_out))`**:
for every continuous non-polynomial activation `ψ : ℝ → ℝ` and compact domain
`K ⊆ EuclideanSpace ℝ (Fin d_in)`, the functions realized by
`ShallowNetwork.singleHiddenLayerSpec d_in M d_out ψ` across widths `M : ℕ` are uniformly dense
in `C(K, EuclideanSpace ℝ (Fin d_out))`. -/
theorem dense_mlp_realize_of_continuous_not_polynomial {d_in d_out : ℕ} {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (hnp : ∀ P : ℝ[X], ∃ t : ℝ, ψ t ≠ P.eval t)
    {K : Set (EuclideanSpace ℝ (Fin d_in))} (hK : IsCompact K) :
    Dense {g : C(K, EuclideanSpace ℝ (Fin d_out)) |
      ∃ (M : ℕ) (θ : (singleHiddenLayerSpec d_in M d_out ψ).Parameters),
        ∀ x : K, g x = WithLp.toLp 2
          ((singleHiddenLayerSpec d_in M d_out ψ).realize θ
            (WithLp.ofLp (x : EuclideanSpace ℝ (Fin d_in))))} := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  refine Metric.dense_iff.mpr fun f ε hε ↦ ?_
  obtain ⟨M, _, θ, hpt, -, -⟩ :=
    exists_mlp_realize_sub_lt_of_continuous_not_polynomial hψ hnp hK f hε
  let g : C(K, EuclideanSpace ℝ (Fin d_out)) :=
    ⟨fun x : K ↦ WithLp.toLp 2 ((singleHiddenLayerSpec d_in M d_out ψ).realize θ
        (WithLp.ofLp (x : EuclideanSpace ℝ (Fin d_in)))),
      (continuous_singleHiddenLayerSpec_realize hψ θ).comp continuous_subtypeVal⟩
  refine ⟨g, ?_, ⟨M, θ, fun _ ↦ rfl⟩⟩
  rw [Metric.mem_ball, ContinuousMap.dist_lt_iff hε]
  intro x
  rw [dist_eq_norm]
  exact hpt x

/-! ### 3. Polynomial Non-Density Sharpness and Concrete `Real.relu` Example -/

/-- **Polynomial activation sharpness obstruction**: for every polynomial `P : ℝ[X]`,
realizations of `singleHiddenLayerSpec 1 M 1 (fun t ↦ P.eval t)` are NOT dense in
`C(K, EuclideanSpace ℝ (Fin 1))` on the unit interval `Set.Icc (0 : ℝ) 1` embedded in
`EuclideanSpace ℝ (Fin 1)`. -/
theorem not_dense_mlp_realize_polynomial (P : ℝ[X]) :
    let K : Set (EuclideanSpace ℝ (Fin 1)) :=
      (fun t : ℝ ↦ WithLp.toLp 2 ![t]) '' Set.Icc (0 : ℝ) 1
    ¬ Dense {g : C(K, EuclideanSpace ℝ (Fin 1)) |
      ∃ (M : ℕ) (θ : (singleHiddenLayerSpec 1 M 1 (fun t ↦ P.eval t)).Parameters),
        ∀ x : K, g x = WithLp.toLp 2
          ((singleHiddenLayerSpec 1 M 1 (fun t ↦ P.eval t)).realize θ
            (WithLp.ofLp (x : EuclideanSpace ℝ (Fin 1))))} := by
  intro K hdense
  let emb : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 ![t]
  have hemb_cont : Continuous emb :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      fin_cases i; exact continuous_id)
  have hK_cpt : IsCompact K := isCompact_Icc.image hemb_cont
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_cpt
  let n : ℕ := P.natDegree
  let f₀ : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    (Polynomial.X ^ (n + 1)).toContinuousMapOn (Set.Icc (0 : ℝ) 1)
  let ε₀ : ℝ := Polynomial.bestUniformError 0 1 n f₀
  have hε₀_ne : ε₀ ≠ 0 := by
    intro h0
    obtain ⟨p, hp, hpf⟩ := Polynomial.bestUniformError_eq_zero_iff.mp h0
    have hinf : Set.Infinite {t : ℝ | p.eval t = (Polynomial.X ^ (n + 1) : ℝ[X]).eval t} := by
      refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹)
        (fun j k hjk ↦ by exact_mod_cast add_right_cancel (inv_inj.mp hjk)) fun k ↦ ?_
      have hk_mem : ((k : ℝ) + 1)⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩
      simpa [f₀] using DFunLike.congr_fun hpf ⟨((k : ℝ) + 1)⁻¹, hk_mem⟩
    have hp_eq : p = Polynomial.X ^ (n + 1) := Polynomial.eq_of_infinite_eval_eq p _ hinf
    rw [hp_eq] at hp
    have hdeg := Polynomial.mem_degreeLE.mp hp
    rw [Polynomial.degree_X_pow (R := ℝ) (n + 1)] at hdeg
    norm_cast at hdeg; omega
  have hε₀_pos : 0 < ε₀ :=
    lt_of_le_of_ne (Polynomial.bestUniformError_nonneg 0 1 n f₀) hε₀_ne.symm
  let i₀ : Fin 1 := 0
  let F : C(K, EuclideanSpace ℝ (Fin 1)) :=
    ⟨fun x : K ↦ emb ((x.val.ofLp i₀) ^ (n + 1)),
      hemb_cont.comp (((continuous_apply i₀).comp
        ((PiLp.continuous_ofLp 2 _).comp continuous_subtypeVal)).pow (n + 1))⟩
  obtain ⟨g, hg_ball, M, θ, hg_eq⟩ := Metric.dense_iff.mp hdense F ε₀ hε₀_pos
  rw [Metric.mem_ball] at hg_ball
  let outIdx : Fin ((singleHiddenLayerSpec 1 M 1 (fun t ↦ P.eval t)).width (Fin.succ 1)) :=
    ⟨0, Nat.one_pos⟩
  let inIdx : Fin ((singleHiddenLayerSpec 1 M 1 (fun t ↦ P.eval t)).width (Fin.castSucc 0)) :=
    ⟨0, Nat.one_pos⟩
  let c_vec : Fin M → ℝ := fun k ↦ (θ 1).1 outIdx k
  let l_vec : Fin M → ℝ := fun k ↦ (θ 0).1 k inIdx
  let b_vec : Fin M → ℝ := fun k ↦ (θ 0).2 k
  obtain ⟨Q₀, hQ₀_deg, hQ₀_eval⟩ :=
    PaperLib.Polynomial.exists_degreeLE_of_mem_ridgeSubmodule P
      (PaperLib.Real.ridgeComb_mem_ridgeSubmodule (fun t ↦ P.eval t) c_vec l_vec b_vec)
  let Q : ℝ[X] := Q₀ + Polynomial.C ((θ 1).2 outIdx)
  have hQ_deg : Q ∈ Polynomial.degreeLE ℝ n :=
    Submodule.add_mem _ hQ₀_deg
      (Polynomial.mem_degreeLE.mpr
        (Polynomial.degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le n))))
  have hnorm_lt : ‖f₀ - Q.toContinuousMapOn (Set.Icc (0 : ℝ) 1)‖ < ε₀ := by
    refine (ContinuousMap.norm_lt_iff _ hε₀_pos).mpr fun t ↦ ?_
    let xt : K := ⟨emb t.val, ⟨t.val, t.property, rfl⟩⟩
    have hdist_xt : dist (g xt) (F xt) < ε₀ :=
      (ContinuousMap.dist_lt_iff hε₀_pos).mp hg_ball xt
    have hreal : (singleHiddenLayerSpec 1 M 1 (fun s ↦ P.eval s)).realize θ
        (WithLp.ofLp (xt : EuclideanSpace ℝ (Fin 1))) i₀ = Q.eval t.val := by
      have hr := singleHiddenLayerSpec_realize_apply θ
        (WithLp.ofLp (xt : EuclideanSpace ℝ (Fin 1))) i₀
      have hsum : (∑ k : Fin M, (θ 1).1 i₀ k *
          P.eval ((∑ l : Fin 1, (θ 0).1 k l * xt.val.ofLp l) + (θ 0).2 k)) =
          PaperLib.Real.ridgeComb (fun s ↦ P.eval s) c_vec l_vec b_vec t.val := by
        simp [c_vec, l_vec, b_vec, xt, emb, i₀, outIdx, inIdx]
      have hbias : (θ 1).2 i₀ = (θ 1).2 outIdx := rfl
      have hQ_ev : Q.eval t.val = Q₀.eval t.val + (θ 1).2 outIdx := by simp [Q]
      exact hr.trans ((congrArg₂ (· + ·) (hsum.trans (hQ₀_eval t.val)) hbias).trans hQ_ev.symm)
    have hcoord_eq : |(f₀ - Q.toContinuousMapOn (Set.Icc (0 : ℝ) 1)) t| =
        ‖g xt - F xt‖ := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
      have hsub : (g xt - F xt).ofLp i₀ = (g xt).ofLp i₀ - (F xt).ofLp i₀ := rfl
      have hg_val : (g xt).ofLp i₀ = Q.eval t.val := by
        rw [hg_eq xt]; exact hreal
      have hF_val : (F xt).ofLp i₀ = t.val ^ (n + 1) := by simp [F, xt, emb, i₀]
      have h0 : (g xt - F xt).ofLp i₀ = Q.eval t.val - t.val ^ (n + 1) := by
        rw [hsub, hg_val, hF_val]
      change _ = Real.sqrt (‖(g xt - F xt).ofLp i₀‖ ^ 2)
      rw [h0, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, abs_sub_comm]
      simp [f₀]
    rw [Real.norm_eq_abs, hcoord_eq, ← dist_eq_norm]
    exact hdist_xt
  exact not_lt_of_ge (Polynomial.bestUniformError_le_of_mem_degreeLE f₀ hQ_deg) hnorm_lt

/-- **2D vector-valued `Real.relu` universal approximation example**: on the closed unit ball
`Metric.closedBall 0 1 ⊆ EuclideanSpace ℝ (Fin 2)`, single-hidden-layer `Real.relu` MLPs
`singleHiddenLayerSpec 2 M 2 Real.relu` approximate the continuous target
`x ↦ (x₀ * x₁, exp x₀)` uniformly in Euclidean `sSup` norm within `1 / 10`. -/
theorem exists_relu_mlp_realize_fin2 :
    let B₂ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let target : C(B₂, EuclideanSpace ℝ (Fin 2)) :=
      ⟨fun x : B₂ ↦ WithLp.toLp 2 ![x.val.ofLp 0 * x.val.ofLp 1, Real.exp (x.val.ofLp 0)], by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
        have hc0 : Continuous (fun x : B₂ ↦ x.val.ofLp 0) :=
          (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtypeVal)
        have hc1 : Continuous (fun x : B₂ ↦ x.val.ofLp 1) :=
          (continuous_apply 1).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtypeVal)
        fin_cases i
        · exact hc0.mul hc1
        · exact Real.continuous_exp.comp hc0⟩
    ∃ (M : ℕ) (_ : 0 < M) (θ : (singleHiddenLayerSpec 2 M 2 Real.relu).Parameters),
      (∀ x : B₂,
        ‖(WithLp.toLp 2 ((singleHiddenLayerSpec 2 M 2 Real.relu).realize θ
          (WithLp.ofLp (x : EuclideanSpace ℝ (Fin 2)))) :
            EuclideanSpace ℝ (Fin 2)) - target x‖ < 1 / 10) ∧
      BddAbove (Set.range fun x : B₂ ↦
        ‖(WithLp.toLp 2 ((singleHiddenLayerSpec 2 M 2 Real.relu).realize θ
          (WithLp.ofLp (x : EuclideanSpace ℝ (Fin 2)))) :
            EuclideanSpace ℝ (Fin 2)) - target x‖) ∧
      sSup (Set.range fun x : B₂ ↦
        ‖(WithLp.toLp 2 ((singleHiddenLayerSpec 2 M 2 Real.relu).realize θ
          (WithLp.ofLp (x : EuclideanSpace ℝ (Fin 2)))) :
            EuclideanSpace ℝ (Fin 2)) - target x‖) < 1 / 10 := by
  intro B₂ target
  exact exists_mlp_realize_sub_lt_of_continuous_not_polynomial Real.continuous_relu
    Real.not_polynomial_relu (isCompact_closedBall 0 1) target (by norm_num)

end ShallowNetwork
