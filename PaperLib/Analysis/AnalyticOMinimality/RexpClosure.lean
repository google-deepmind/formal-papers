module

public import PaperLib.Analysis.AnalyticOMinimality.RexpFamily
import PaperLib.Analysis.AnalyticOMinimality.RexpCompactify
import PaperLib.Analysis.AnalyticOMinimality.RexpCutting
import PaperLib.Analysis.AnalyticOMinimality.RexpJet
import PaperLib.Analysis.AnalyticOMinimality.RexpSlice
import PaperLib.Analysis.AnalyticOMinimality.RexpFrontier
import PaperLib.Analysis.AnalyticOMinimality.KhovanskiiComponents

/-!
# Model Completeness of the Restricted Exponential Field $\mathbb{R}_{\mathrm{rexp}}$

This module completes Layer 3 of the proof of Wilkie's theorem by combining the jet lifting
machinery (`RexpJet`), smooth curve decomposition (`RexpCutting`), finite bad-slice theorem
(`RexpSlice`), uniform Puiseux frontier curve selection (`RexpFrontier`), Khovanskii's uniform
component bound (`KhovanskiiComponents`), and the slice-frontier criterion (`RexpCompactify`)
to establish complement closure of existentially definable sets and model completeness of
$\mathbb{R}_{\mathrm{rexp}}$.

## Main Results

* `Real.isExistentialDefinableIn_rexp_compl`: existentially `rexp`-definable sets are closed
  under complement in every dimension.
* `Real.hasExistentialDefinableElimination_rexp`: every $\mathbb{R}$-definable subset of
  $\mathbb{R}^n$ in `realExpansion rexpFunctionFamily` is existentially definable.
* `Real.isModelComplete_rexp`: `(realExpansionTheory rexpFunctionFamily).IsModelComplete`.
-/

open scoped Topology
open Filter FirstOrder FirstOrder.Language

namespace Real

/-! ### Section 1: Finite Connected-Component Projection & Basic Jet Sets -/

private lemma connectedComponentIn_eq_singleton_of_finite {S : Set ℝ} (hS : S.Finite) {s : ℝ}
    (hs : s ∈ S) : connectedComponentIn S s = {s} := by
  refine Set.Subset.antisymm (fun t ht ↦ ?_) (Set.singleton_subset_iff.mpr
    (mem_connectedComponentIn hs))
  rw [Set.mem_singleton_iff]
  by_contra hne
  have hord := (isConnected_connectedComponentIn_iff.mpr hs).isPreconnected.ordConnected
  have hsub := connectedComponentIn_subset S s
  have hs_mem : s ∈ connectedComponentIn S s := mem_connectedComponentIn hs
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hIoo : Set.Ioo t s ⊆ S :=
      (Set.Ioo_subset_Icc_self.trans (hord.out ht hs_mem)).trans hsub
    exact (Set.Ioo_infinite hlt) (hS.subset hIoo)
  · have hIoo : Set.Ioo s t ⊆ S :=
      (Set.Ioo_subset_Icc_self.trans (hord.out hs_mem ht)).trans hsub
    exact (Set.Ioo_infinite hgt) (hS.subset hIoo)

private lemma ncard_le_of_finite_subset_image_connectedComponent {X : Type*}
    [TopologicalSpace X] {W : Set X} {f : X → ℝ} (hf : Continuous f) {F : Set ℝ}
    (hF : F.Finite) (hsub : f '' W ⊆ F) {K : ℕ}
    (hW : ((fun x ↦ connectedComponentIn W x) '' W).Finite ∧
      ((fun x ↦ connectedComponentIn W x) '' W).ncard ≤ K) :
    (f '' W).Finite ∧ (f '' W).ncard ≤ K := by
  have hfin : (f '' W).Finite := hF.subset hsub
  have himg := ncard_connectedComponentIn_image_le hf.continuousOn hW.1 hW.2
  refine ⟨hfin, ?_⟩
  have hcard_eq :
      (f '' W).ncard = ((fun s ↦ connectedComponentIn (f '' W) s) '' (f '' W)).ncard := by
    refine Set.ncard_congr (fun s _ ↦ connectedComponentIn (f '' W) s)
      (fun _ hs ↦ Set.mem_image_of_mem _ hs) (fun s₁ s₂ hs₁ hs₂ h ↦ ?_)
      (fun C ⟨s, hs, hC⟩ ↦ ⟨s, hs, hC⟩)
    rw [connectedComponentIn_eq_singleton_of_finite hfin hs₁,
      connectedComponentIn_eq_singleton_of_finite hfin hs₂,
      Set.singleton_eq_singleton_iff] at h
    exact h
  rw [hcard_eq]
  exact himg.2

private lemma finite_iUnion_ncard_le {ι : Type*} [Fintype ι] {α : Type*}
    (A : ι → Set α) (K : ι → ℕ) (hA : ∀ i, (A i).Finite ∧ (A i).ncard ≤ K i) :
    (⋃ i, A i).Finite ∧ (⋃ i, A i).ncard ≤ ∑ i : ι, K i := by
  classical
  refine ⟨Set.finite_iUnion fun i ↦ (hA i).1, ?_⟩
  have hsub : ∀ s : Finset ι, (⋃ i ∈ s, A i).Finite ∧
      (⋃ i ∈ s, A i).ncard ≤ ∑ i ∈ s, K i := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have heq : (⋃ i ∈ insert a s, A i) = A a ∪ ⋃ i ∈ s, A i := by ext x; simp
      rw [heq]
      exact ⟨(hA a).1.union ih.1,
        (Set.ncard_union_le (A a) _).trans (Nat.add_le_add (hA a).2 ih.2)⟩
  simpa using (hsub Finset.univ).2

private lemma isQFDefinableIn_rexp_of_basicExp_cube {N r : ℕ} (hr : r ≤ N)
    {ιP ιQ : Type*} [Finite ιP] [Finite ιQ]
    (P : ιP → MvPolynomial (Fin N ⊕ Fin r) ℝ)
    (Q : ιQ → MvPolynomial (Fin N ⊕ Fin r) ℝ)
    (hcube : ∀ w : Fin N → ℝ,
      (∀ i, evalExpPoly hr (P i) w = 0) → (∀ j, 0 < evalExpPoly hr (Q j) w) →
      ∀ a : Fin r, w (Fin.castLE hr a) ∈ Set.Icc (-1 : ℝ) 1) :
    IsQFDefinableIn rexpFunctionFamily
      {w : Fin N → ℝ | (∀ i, evalExpPoly hr (P i) w = 0) ∧
        (∀ j, 0 < evalExpPoly hr (Q j) w)} := by
  have hIcc : IsQFDefinableIn rexpFunctionFamily
      (⋂ a : Fin r, ({w : Fin N → ℝ | (-1 : ℝ) ≤ w (Fin.castLE hr a)} ∩
        {w : Fin N → ℝ | w (Fin.castLE hr a) ≤ 1})) :=
    IsQFDefinableIn.iInter _ fun a ↦
      (IsQFDefinableIn.sublevel (IsTermFun.const (-1)) (IsTermFun.proj (Fin.castLE hr a))).inter
        (IsQFDefinableIn.sublevel (IsTermFun.proj (Fin.castLE hr a)) (IsTermFun.const 1))
  have hP : IsQFDefinableIn rexpFunctionFamily
      (⋂ i : ιP, {w : Fin N → ℝ | evalRexpPoly hr (P i) w = 0}) :=
    IsQFDefinableIn.iInter _ fun i ↦
      IsQFDefinableIn.eqLocus (isTermFun_evalRexpPoly hr (P i)) IsTermFun.zero
  have hQ : IsQFDefinableIn rexpFunctionFamily
      (⋂ j : ιQ, {w : Fin N → ℝ | 0 < evalRexpPoly hr (Q j) w}) :=
    IsQFDefinableIn.iInter _ fun j ↦
      IsQFDefinableIn.ltLocus IsTermFun.zero (isTermFun_evalRexpPoly hr (Q j))
  refine ((hIcc.inter hP).inter hQ).of_eq (Set.ext fun w ↦ ?_)
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hcc, hPw⟩, hQw⟩
    have hc' : ∀ a : Fin r, w (Fin.castLE hr a) ∈ Set.Icc (-1 : ℝ) 1 := hcc
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [← evalRexpPoly_eq_evalExpPoly hr (P i) hc']; exact hPw i
    · rw [← evalRexpPoly_eq_evalExpPoly hr (Q j) hc']; exact hQw j
  · rintro ⟨hPw, hQw⟩
    have hc' := hcube w hPw hQw
    refine ⟨⟨hc', fun i ↦ ?_⟩, fun j ↦ ?_⟩
    · rw [evalRexpPoly_eq_evalExpPoly hr (P i) hc']; exact hPw i
    · rw [evalRexpPoly_eq_evalExpPoly hr (Q j) hc']; exact hQw j

private lemma exists_khovanskii_jet_slice_bound {n m D : ℕ}
    {ιP ιQ : Type*} [Finite ιP] [Finite ιQ]
    (P : ιP → MvPolynomial (Fin (((n + 1) + m) + m * D) ⊕ Fin ((n + 1) + m)) ℝ)
    (Q : ιQ → MvPolynomial (Fin (((n + 1) + m) + m * D) ⊕ Fin ((n + 1) + m)) ℝ) :
    ∃ K : ℕ, ∀ x : Fin n → ℝ,
      let eTot : Fin (((n + 1) + m) + m * D) ≃ Fin (n + ((1 + m) + m * D)) :=
        (Fin.castOrderIso (by omega)).toEquiv
      let Wx : Set (Fin ((1 + m) + m * D) → ℝ) :=
        {u | (∀ i, evalExpPoly (Nat.le_add_right _ _) (P i) (Fin.append x u ∘ eTot) = 0) ∧
          (∀ j, 0 < evalExpPoly (Nat.le_add_right _ _) (Q j) (Fin.append x u ∘ eTot))}
      ((fun u ↦ connectedComponentIn Wx u) '' Wx).Finite ∧
      ((fun u ↦ connectedComponentIn Wx u) '' Wx).ncard ≤ K := by
  classical
  let eTot : Fin (((n + 1) + m) + m * D) ≃ Fin (n + ((1 + m) + m * D)) :=
    (Fin.castOrderIso (by omega)).toEquiv
  let eExp : Fin ((n + 1) + m) ≃ Fin (n + (1 + m)) :=
    (Fin.castOrderIso (by omega)).toEquiv
  obtain ⟨p, ⟨eP0⟩⟩ := Finite.exists_equiv_fin ιP
  obtain ⟨q, ⟨eQ0⟩⟩ := Finite.exists_equiv_fin ιQ
  let eP : Fin p ≃ ιP := eP0.symm
  let eQ : Fin q ≃ ιQ := eQ0.symm
  let P' : Fin p → MvPolynomial (Fin (n + ((1 + m) + m * D)) ⊕ Fin (n + (1 + m))) ℝ :=
    fun i ↦ MvPolynomial.rename (Sum.map eTot eExp) (P (eP i))
  let Q' : Fin q → MvPolynomial (Fin (n + ((1 + m) + m * D)) ⊕ Fin (n + (1 + m))) ℝ :=
    fun j ↦ MvPolynomial.rename (Sum.map eTot eExp) (Q (eQ j))
  let d : ℕ := max (Finset.univ.sup fun i : Fin p ↦ (P' i).totalDegree)
    (Finset.univ.sup fun j : Fin q ↦ (Q' j).totalDegree)
  obtain ⟨K, hK⟩ := exists_khovanskii_basic_component_bound p q ((1 + m) + m * D) (1 + m) d
    (Nat.le_add_right _ _)
  refine ⟨K, fun x ↦ ?_⟩
  let Px := fun i : Fin p ↦ specializeLeftExpPoly x (P' i)
  let Qx := fun j : Fin q ↦ specializeLeftExpPoly x (Q' j)
  have hPx_deg : ∀ i : Fin p, (Px i).totalDegree ≤ d := fun i ↦
    (totalDegree_specializeLeftExpPoly_le x (P' i)).trans
      ((Finset.le_sup (f := fun i : Fin p ↦ (P' i).totalDegree) (Finset.mem_univ i)).trans
        (le_max_left _ _))
  have hQx_deg : ∀ j : Fin q, (Qx j).totalDegree ≤ d := fun j ↦
    (totalDegree_specializeLeftExpPoly_le x (Q' j)).trans
      ((Finset.le_sup (f := fun j : Fin q ↦ (Q' j).totalDegree) (Finset.mem_univ j)).trans
        (le_max_right _ _))
  have hrename : ∀ (R : MvPolynomial (Fin (((n + 1) + m) + m * D) ⊕ Fin ((n + 1) + m)) ℝ)
      (u : Fin ((1 + m) + m * D) → ℝ),
      evalExpPoly (Nat.le_add_right _ _) (specializeLeftExpPoly x
        (MvPolynomial.rename (Sum.map eTot eExp) R)) u =
      evalExpPoly (Nat.le_add_right _ _) R (Fin.append x u ∘ eTot) := fun R u ↦ by
    rw [evalExpPoly_specializeLeftExpPoly (Nat.le_add_right _ _)]
    rw [evalExpPoly_def, evalExpPoly_def, MvPolynomial.eval_rename]
    refine congrArg (fun f ↦ MvPolynomial.eval f R) (funext fun s ↦ ?_)
    rcases s with a | a
    · rfl
    · simp only [Function.comp_apply, Sum.map_inr, Sum.elim_inr]
      congr 1
  have hWx_eq : {u : Fin ((1 + m) + m * D) → ℝ |
        (∀ i : Fin p, evalExpPoly (Nat.le_add_right _ _) (Px i) u = 0) ∧
        (∀ j : Fin q, 0 < evalExpPoly (Nat.le_add_right _ _) (Qx j) u)} =
      {u | (∀ i, evalExpPoly (Nat.le_add_right _ _) (P i) (Fin.append x u ∘ eTot) = 0) ∧
        (∀ j, 0 < evalExpPoly (Nat.le_add_right _ _) (Q j) (Fin.append x u ∘ eTot))} := by
    ext u
    simp only [Set.mem_ofPred_eq, Px, Qx, P', Q', hrename]
    refine and_congr
      ⟨fun h i ↦ by simpa using h (eP.symm i), fun h i ↦ h (eP i)⟩
      ⟨fun h j ↦ by simpa using h (eQ.symm j), fun h j ↦ h (eQ j)⟩
  simpa only [hWx_eq] using hK Px Qx hPx_deg hQx_deg

/-! ### Section 2: Embedding Base Polynomials & Continuity Helpers -/

private noncomputable def embedBasePoly {n m D : ℕ}
    (P : MvPolynomial (Fin ((n + 1) + m) ⊕ Fin ((n + 1) + m)) ℝ) :
    MvPolynomial (Fin (((n + 1) + m) + m * D) ⊕ Fin ((n + 1) + m)) ℝ :=
  MvPolynomial.rename (Sum.map (Fin.castAdd (m * D)) id) P

private lemma evalExpPoly_embedBasePoly {n m D : ℕ}
    (P : MvPolynomial (Fin ((n + 1) + m) ⊕ Fin ((n + 1) + m)) ℝ)
    (w : Fin (((n + 1) + m) + m * D) → ℝ) :
    evalExpPoly (Nat.le_add_right _ _) (embedBasePoly P) w =
      evalExpPoly le_rfl P (Fin.append (Fin.snoc (jetX w) (jetS0 w)) (jetC0 w)) := by
  have hbase : ∀ a : Fin ((n + 1) + m),
      w (Fin.castAdd (m * D) a) =
        Fin.append (Fin.snoc (jetX w) (jetS0 w)) (jetC0 w) a := fun a ↦ by
    refine Fin.addCases (fun u ↦ ?_) (fun j ↦ ?_) a
    · refine Fin.lastCases (by rw [Fin.append_left, Fin.snoc_last]; rfl)
        (fun i ↦ by rw [Fin.append_left, Fin.snoc_castSucc]; rfl) u
    · rw [Fin.append_right]; rfl
  rw [evalExpPoly_def, evalExpPoly_def, embedBasePoly, MvPolynomial.eval_rename]
  refine congrArg (fun f ↦ MvPolynomial.eval f P) (funext fun s ↦ ?_)
  rcases s with a | a
  · simpa using hbase a
  · simp only [Function.comp_apply, Sum.map_inr, Sum.elim_inr, id_eq]
    congr 1
    exact hbase a

private lemma continuous_evalExpPoly {n r : ℕ} (hr : r ≤ n)
    (P : MvPolynomial (Fin n ⊕ Fin r) ℝ) : Continuous (evalExpPoly hr P) :=
  continuous_iff_continuousAt.mpr fun x ↦ (analyticOnNhd_evalExpPoly hr P x trivial).continuousAt

private lemma tendsto_add_mul_pow_nhdsWithin (a b : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun t : ℝ ↦ a + b * t ^ k) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
  have hc : Continuous (fun t : ℝ ↦ a + b * t ^ k) :=
    continuous_const.add (continuous_const.mul (continuous_pow k))
  have h0 : a + b * (0 : ℝ) ^ k = a := by rw [zero_pow (by omega), mul_zero, add_zero]
  simpa only [h0] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

/-! ### Section 3: Uniform Frontier Capture for Smooth Curve Pieces -/

private theorem exists_frontier_capture_smoothCurvePiece {n m : ℕ} (Y : SmoothCurvePiece n m)
    (hprop : ∀ (x : Fin n → ℝ) (s₀ : ℝ) (y₀ : Fin m → ℝ),
      Fin.append (Fin.snoc x s₀) y₀ ∈ Y.locus →
      ∃ γ : ℝ → Fin m → ℝ, AnalyticAt ℝ γ s₀ ∧ γ s₀ = y₀ ∧
        ∀ᶠ s in 𝓝 s₀, Fin.append (Fin.snoc x s) (γ s) ∈ Y.locus) :
    ∃ (B : Set (Fin (n + 1) → ℝ)) (K : ℕ),
      IsExistentialDefinableIn rexpFunctionFamily B ∧
      (∀ x : Fin n → ℝ, ({s : ℝ | Fin.snoc x s ∈ B}).Finite ∧
        ({s : ℝ | Fin.snoc x s ∈ B}).ncard ≤ K) ∧
      (∀ x : Fin n → ℝ, frontier (Y.projSlice x) ∩ Set.Ioo (-1 : ℝ) 1 ⊆
        {s : ℝ | Fin.snoc x s ∈ B}) := by
  classical
  obtain ⟨N, E, hN, hPuiseux⟩ := exists_uniform_puiseux_frontier_curve Y hprop
  obtain ⟨EF, hEF⟩ := exists_uniform_F_residual_order Y
  let D : ℕ := max (2 * E + 1) (E + N * Finset.univ.sup EF)
  have hD_newton : 2 * E + 1 ≤ D := le_max_left _ _
  have hD_E : E ≤ D := by omega
  have hD_F : ∀ a : Fin Y.q, E + N * EF a ≤ D := fun a ↦
    (Nat.add_le_add_left (Nat.mul_le_mul_left N
      (Finset.le_sup (f := EF) (Finset.mem_univ a))) E).trans (le_max_right _ _)
  let M : ℕ := ((n + 1) + m) + m * D
  let R : ℕ := (n + 1) + m
  let hr : R ≤ M := Nat.le_add_right _ _
  let Gext : Fin (Y.r + m) → MvPolynomial (Fin R ⊕ Fin R) ℝ :=
    Fin.addCases Y.G (fun l ↦ 1 - (MvPolynomial.X (Sum.inl (Fin.natAdd (n + 1) l))) ^ 2)
  let B_Y : MvPolynomial (Fin R ⊕ Fin R) ℝ :=
    fiberJacDet Y.H * ∏ idx : Fin (Y.r + m), Gext idx
  let signVal : Bool → ℝ := fun b ↦ if b then 1 else -1
  let Pattern :=
    Bool × Bool × Fin (E + 1) × (Fin (Y.r + m) → Fin (E + 1)) × (Fin m → Fin 3)
  let ιP :=
    Fin m ⊕ Unit ⊕ (Fin m × Fin (D + 1)) ⊕ (Fin Y.q × Fin (D + 1)) ⊕
      Fin (D + 1) ⊕ (Fin (Y.r + m) × Fin (D + 1))
  let ιQ := Fin n ⊕ Unit ⊕ Fin m ⊕ Unit ⊕ Fin (Y.r + m)
  let xVar (i : Fin n) : MvPolynomial (Fin M ⊕ Fin R) ℝ :=
    MvPolynomial.X (Sum.inl (Fin.castAdd (m * D) (Fin.castAdd m i.castSucc)))
  let sVar : MvPolynomial (Fin M ⊕ Fin R) ℝ :=
    MvPolynomial.X (Sum.inl (Fin.castAdd (m * D) (Fin.castAdd m (Fin.last n))))
  let cVar (l : Fin m) : MvPolynomial (Fin M ⊕ Fin R) ℝ :=
    MvPolynomial.X (Sum.inl (Fin.castAdd (m * D) (Fin.natAdd (n + 1) l)))
  let eqFam (pat : Pattern) : ιP → MvPolynomial (Fin M ⊕ Fin R) ℝ :=
    let σ := signVal pat.1
    let kΔ := pat.2.2.1
    let kG := pat.2.2.2.1
    let κ := pat.2.2.2.2
    Sum.elim
      (fun l ↦ if κ l = 0 then cVar l + 1 else if κ l = 1 then cVar l - 1 else 0)
      (Sum.elim
        (fun _ ↦ embedBasePoly B_Y)
        (Sum.elim
          (fun p ↦ jetCoeffPoly n m N D σ (Y.H p.1) p.2)
          (Sum.elim
            (fun p ↦ jetCoeffPoly n m N D σ (Y.F p.1) p.2)
            (Sum.elim
              (fun j ↦ if j.val < kΔ.val then jetCoeffPoly n m N D σ (fiberJacDet Y.H) j else 0)
              (fun p ↦ if p.2.val < (kG p.1).val then
                jetCoeffPoly n m N D σ (Gext p.1) p.2 else 0)))))
  let posFam (pat : Pattern) : ιQ → MvPolynomial (Fin M ⊕ Fin R) ℝ :=
    let σ := signVal pat.1
    let sΔ := signVal pat.2.1
    let kΔ := pat.2.2.1
    let kG := pat.2.2.2.1
    let κ := pat.2.2.2.2
    Sum.elim
      (fun i ↦ 1 - (xVar i) ^ 2)
      (Sum.elim
        (fun _ ↦ 1 - sVar ^ 2)
        (Sum.elim
          (fun l ↦ if κ l = 2 then 1 - (cVar l) ^ 2 else 1)
          (Sum.elim
            (fun _ ↦ MvPolynomial.C sΔ *
              jetCoeffPoly n m N D σ (fiberJacDet Y.H) ⟨kΔ.val, by omega⟩)
            (fun idx ↦ jetCoeffPoly n m N D σ (Gext idx) ⟨(kG idx).val, by omega⟩))))
  let W (pat : Pattern) : Set (Fin M → ℝ) :=
    {w | (∀ i : ιP, evalExpPoly hr (eqFam pat i) w = 0) ∧
      (∀ j : ιQ, 0 < evalExpPoly hr (posFam pat j) w)}
  have hW_cube : ∀ (pat : Pattern) (w : Fin M → ℝ),
      (∀ i : ιP, evalExpPoly hr (eqFam pat i) w = 0) →
      (∀ j : ιQ, 0 < evalExpPoly hr (posFam pat j) w) →
      ∀ a : Fin R, w (Fin.castLE hr a) ∈ Set.Icc (-1 : ℝ) 1 := fun pat w hP hQ a ↦ by
    have hcast : ∀ b : Fin R, Fin.castLE hr b = Fin.castAdd (m * D) b := fun _ ↦ Fin.ext rfl
    rw [hcast]
    refine Fin.addCases (fun u ↦ ?_) (fun l ↦ ?_) a
    · refine Fin.lastCases ?_ (fun i ↦ ?_) u
      · have hs := hQ (Sum.inr (Sum.inl ()))
        simp only [posFam, Sum.elim_inr, Sum.elim_inl, sVar, evalExpPoly_def, map_sub, map_one,
          map_pow, MvPolynomial.eval_X] at hs
        exact ⟨by nlinarith, by nlinarith⟩
      · have hx := hQ (Sum.inl i)
        simp only [posFam, Sum.elim_inl, xVar, evalExpPoly_def, map_sub, map_one, map_pow,
          MvPolynomial.eval_X] at hx
        exact ⟨by nlinarith, by nlinarith⟩
    · have hl := hP (Sum.inl l)
      have hlq := hQ (Sum.inr (Sum.inr (Sum.inl l)))
      have hk : pat.2.2.2.2 l = 0 ∨ pat.2.2.2.2 l = 1 ∨ pat.2.2.2.2 l = 2 := by
        generalize pat.2.2.2.2 l = k; fin_cases k <;> simp
      rcases hk with h0 | h1 | h2
      · simp only [eqFam, Sum.elim_inl, h0, ↓reduceIte, cVar, evalExpPoly_def, map_add, map_one,
          MvPolynomial.eval_X] at hl
        exact ⟨by linarith, by linarith⟩
      · simp only [eqFam, Sum.elim_inl, h1, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, cVar,
          evalExpPoly_def, map_sub, map_one, MvPolynomial.eval_X] at hl
        exact ⟨by linarith, by linarith⟩
      · simp only [posFam, Sum.elim_inr, Sum.elim_inl, h2, ↓reduceIte, cVar, evalExpPoly_def,
          map_sub, map_one, map_pow, MvPolynomial.eval_X] at hlq
        exact ⟨by nlinarith, by nlinarith⟩
  let eProj : Fin M ≃ Fin ((n + 1) + (m + m * D)) := (Fin.castOrderIso (by omega)).toEquiv
  let Bpat (pat : Pattern) : Set (Fin (n + 1) → ℝ) :=
    {z | ∃ v : Fin (m + m * D) → ℝ, Fin.append z v ∘ eProj ∈ W pat}
  have hBpat_ex : ∀ pat : Pattern, IsExistentialDefinableIn rexpFunctionFamily (Bpat pat) := by
    intro pat
    have hW_qf : IsQFDefinableIn rexpFunctionFamily (W pat) :=
      isQFDefinableIn_rexp_of_basicExp_cube hr (eqFam pat) (posFam pat) (hW_cube pat)
    exact (IsExistentialDefinableIn.of_isQFDefinableIn (hW_qf.preimage_coord eProj)).proj_append
  -- Backward soundness: every `z ∈ Bpat pat` lifts to a curve in `Y.locus`.
  have hBpat_bad : ∀ (pat : Pattern) (x : Fin n → ℝ) (s₀ : ℝ),
      Fin.snoc x s₀ ∈ Bpat pat → s₀ ∈ Y.badSlice x := by
    intro pat x s₀ ⟨v, hvW⟩
    let w : Fin M → ℝ := Fin.append (Fin.snoc x s₀) v ∘ eProj
    have hwW : w ∈ W pat := hvW
    have hx_eq : jetX w = x := by
      ext i
      change w (Fin.castAdd (m * D) (Fin.castAdd m i.castSucc)) = x i
      simp only [w, Function.comp_apply]
      have hcast : eProj (Fin.castAdd (m * D) (Fin.castAdd m i.castSucc)) =
          Fin.castAdd (m + m * D) i.castSucc := Fin.ext rfl
      rw [hcast, Fin.append_left, Fin.snoc_castSucc]
    have hs_eq : jetS0 w = s₀ := by
      change w (Fin.castAdd (m * D) (Fin.castAdd m (Fin.last n))) = s₀
      simp only [w, Function.comp_apply]
      have hcast : eProj (Fin.castAdd (m * D) (Fin.castAdd m (Fin.last n))) =
          Fin.castAdd (m + m * D) (Fin.last n) := Fin.ext rfl
      rw [hcast, Fin.append_left, Fin.snoc_last]
    let σ := signVal pat.1
    let kΔ := pat.2.2.1
    let kG := pat.2.2.2.1
    have hσ_or : σ = 1 ∨ σ = -1 := by
      dsimp only [σ, signVal]; cases pat.1 <;> simp
    have hH_zero : ∀ (i : Fin m) (k : Fin (D + 1)),
        evalExpPoly hr (jetCoeffPoly n m N D σ (Y.H i) k) w = 0 := fun i k ↦
      hwW.1 (Sum.inr (Sum.inr (Sum.inl (i, k))))
    have hF_zero : ∀ (a : Fin Y.q) (k : Fin (D + 1)),
        evalExpPoly hr (jetCoeffPoly n m N D σ (Y.F a) k) w = 0 := fun a k ↦
      hwW.1 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (a, k)))))
    have hΔ_prev : ∀ j : Fin (D + 1), j.val < kΔ.val →
        evalExpPoly hr (jetCoeffPoly n m N D σ (fiberJacDet Y.H) j) w = 0 := fun j hj ↦ by
      have h := hwW.1 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))
      dsimp only [eqFam, Sum.elim_inr, Sum.elim_inl] at h
      have hj' : j.val < pat.2.2.1.val := hj
      simpa only [hj', ↓reduceIte] using h
    have hΔ_ne : evalExpPoly hr
        (jetCoeffPoly n m N D σ (fiberJacDet Y.H) ⟨kΔ.val, by omega⟩) w ≠ 0 := by
      have hpos := hwW.2 (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
      simp only [posFam, Sum.elim_inr, Sum.elim_inl, evalExpPoly_def, map_mul,
        MvPolynomial.eval_C] at hpos
      intro h0
      rw [evalExpPoly_def] at h0
      rw [h0, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨yStar, C, hC0, hlift⟩ :=
      exists_newton_lift_of_jet hN hD_newton σ Y.H w hH_zero ⟨kΔ, hΔ_prev, hΔ_ne⟩
    have hlift_norm : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        ‖yStar t - jetCurve w t‖ ≤ C * t ^ (D + 1 - E) :=
      hlift.mono fun _ h ↦ h.1
    have hGext_pos : ∀ idx : Fin (Y.r + m), ∀ᶠ t in 𝓝[>] (0 : ℝ),
        0 < evalExpPoly le_rfl (Gext idx)
          (Fin.append (Fin.snoc x (s₀ + σ * t ^ N)) (yStar t)) := fun idx ↦ by
      have hprev : ∀ j : Fin (D + 1), j.val < (kG idx).val →
          evalExpPoly hr (jetCoeffPoly n m N D σ (Gext idx) j) w = 0 := fun j hj ↦ by
        have h := hwW.1 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (idx, j))))))
        dsimp only [eqFam, Sum.elim_inr] at h
        have hj' : j.val < (pat.2.2.2.1 idx).val := hj
        simpa only [hj', ↓reduceIte] using h
      have hpos : 0 < evalExpPoly hr
          (jetCoeffPoly n m N D σ (Gext idx) ⟨(kG idx).val, by omega⟩) w :=
        hwW.2 (Sum.inr (Sum.inr (Sum.inr (Sum.inr idx))))
      simpa only [hx_eq, hs_eq] using
        eventually_pos_of_lift_jetCoeffPoly_pos hN hD_newton σ (Gext idx) w hlift_norm
          (kG idx) hprev hpos
    have hx_open : x ∈ wOpenCube n := by
      rw [mem_wUnitCube_iff]
      intro i
      have hi := hwW.2 (Sum.inl i)
      simp only [posFam, Sum.elim_inl, xVar, evalExpPoly_def, map_sub, map_one, map_pow,
        MvPolynomial.eval_X] at hi
      have hxi : w (Fin.castAdd (m * D) (Fin.castAdd m i.castSucc)) = x i := by
        rw [← hx_eq]; rfl
      rw [hxi] at hi
      exact ⟨by nlinarith, by nlinarith⟩
    have hs_open : s₀ ∈ Set.Ioo (-1 : ℝ) 1 := by
      have hs := hwW.2 (Sum.inr (Sum.inl ()))
      simp only [posFam, Sum.elim_inr, Sum.elim_inl, sVar, evalExpPoly_def, map_sub, map_one,
        map_pow, MvPolynomial.eval_X] at hs
      have hsi : w (Fin.castAdd (m * D) (Fin.castAdd m (Fin.last n))) = s₀ := hs_eq
      rw [hsi] at hs
      exact ⟨by nlinarith, by nlinarith⟩
    have htend_s : Tendsto (fun t : ℝ ↦ s₀ + σ * t ^ N) (𝓝[>] (0 : ℝ)) (𝓝 s₀) :=
      tendsto_add_mul_pow_nhdsWithin s₀ σ hN
    have hs_ev_open : ∀ᶠ t in 𝓝[>] (0 : ℝ), s₀ + σ * t ^ N ∈ Set.Ioo (-1 : ℝ) 1 :=
      htend_s.eventually (isOpen_Ioo.mem_nhds hs_open)
    have hcube_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        Fin.append (Fin.snoc x (s₀ + σ * t ^ N)) (yStar t) ∈ wOpenCube ((n + 1) + m) := by
      have hy_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          ∀ l : Fin m, yStar t l ∈ Set.Ioo (-1 : ℝ) 1 := by
        rw [Filter.eventually_all]
        intro l
        refine (hGext_pos (Fin.natAdd Y.r l)).mono fun t ht ↦ ?_
        simp only [Gext, Fin.addCases_right, evalExpPoly_def, map_sub, map_one, map_pow,
          MvPolynomial.eval_X, Sum.elim_inl, Fin.append_right] at ht
        exact ⟨by nlinarith, by nlinarith⟩
      filter_upwards [hs_ev_open, hy_ev] with t hst hyt
      rw [openUnitCube_append_iff]
      refine ⟨?_, mem_wUnitCube_iff.mpr hyt⟩
      rw [mem_wUnitCube_iff]
      intro u
      refine Fin.lastCases (by simpa using hst) (fun i ↦ ?_) u
      simpa using mem_wUnitCube_iff.mp hx_open i
    have hF_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a : Fin Y.q,
        evalExpPoly le_rfl (Y.F a)
          (Fin.append (Fin.snoc x (s₀ + σ * t ^ N)) (yStar t)) = 0 := by
      rw [Filter.eventually_all]
      intro a
      obtain ⟨C', hC'⟩ :=
        eventually_abs_le_of_lift_jetCoeffPoly_zero hN hD_E σ (Y.F a) w hlift_norm (hF_zero a)
      refine hEF a N D E hN (hD_F a) σ hσ_or x s₀ yStar C' ?_
      filter_upwards [hcube_ev, hlift, hC'] with t hc hl hr'
      exact ⟨hc, by simpa only [hx_eq, hs_eq] using hl.2.1,
        by simpa only [hx_eq, hs_eq] using hl.2.2, by simpa only [hx_eq, hs_eq] using hr'⟩
    have hG_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ b : Fin Y.r,
        0 < evalExpPoly le_rfl (Y.G b)
          (Fin.append (Fin.snoc x (s₀ + σ * t ^ N)) (yStar t)) := by
      rw [Filter.eventually_all]
      intro b
      simpa only [Gext, Fin.addCases_left] using hGext_pos (Fin.castAdd m b)
    have hslice_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), (s₀ + σ * t ^ N, yStar t) ∈ Y.slice x := by
      filter_upwards [hcube_ev, hlift, hF_ev, hG_ev] with t hc hl hF hG
      exact ⟨hc, by simpa only [hx_eq, hs_eq] using hl.2.1,
        by simpa only [hx_eq, hs_eq] using hl.2.2, hF, hG⟩
    -- Limit as `t → 0+` lands at `(s₀, jetC0 w) ∈ closure (Y.slice x) \ Y.slice x`.
    have htend_jc : Tendsto (jetCurve w) (𝓝[>] (0 : ℝ)) (𝓝 (jetC0 w)) := by
      simpa only [jetCurve_zero] using
        ((continuous_jetCurve w).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have htend_diff :
        Tendsto (fun t : ℝ ↦ yStar t - jetCurve w t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound : Tendsto (fun t : ℝ ↦ C * t ^ (D + 1 - E)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa only [zero_add] using
          tendsto_add_mul_pow_nhdsWithin (0 : ℝ) C (by omega : 1 ≤ D + 1 - E)
      exact squeeze_zero' (Eventually.of_forall fun t ↦ norm_nonneg _) hlift_norm hbound
    have htend_y : Tendsto yStar (𝓝[>] (0 : ℝ)) (𝓝 (jetC0 w)) := by
      have hadd := htend_diff.add htend_jc
      simp only [sub_add_cancel, zero_add] at hadd
      exact hadd
    have hcl : (s₀, jetC0 w) ∈ closure (Y.slice x) :=
      mem_closure_of_tendsto (htend_s.prodMk_nhds htend_y) hslice_ev
    have hnot : (s₀, jetC0 w) ∉ Y.slice x := by
      intro hmem
      have hB0 : evalExpPoly hr (embedBasePoly B_Y) w = 0 := hwW.1 (Sum.inr (Sum.inl ()))
      rw [evalExpPoly_embedBasePoly, hx_eq, hs_eq] at hB0
      simp only [B_Y, evalExpPoly_def, map_mul, map_prod] at hB0
      rw [mul_eq_zero, Finset.prod_eq_zero_iff] at hB0
      rcases hB0 with hΔ0 | ⟨idx, _, hG0⟩
      · exact hmem.2.2.1 hΔ0
      · refine Fin.addCases (fun b ↦ ?_) (fun l ↦ ?_) idx hG0
        · intro hb0
          have hpos := hmem.2.2.2.2 b
          simp only [Gext, Fin.addCases_left, evalExpPoly_def] at hb0 hpos
          linarith
        · intro hl0
          have hl := mem_wUnitCube_iff.mp (openUnitCube_append_iff.mp hmem.1).2 l
          simp only [Gext, Fin.addCases_right, map_sub, map_one, map_pow,
            MvPolynomial.eval_X, Sum.elim_inl, Fin.append_right] at hl0
          nlinarith [hl.1, hl.2]
    exact ⟨jetC0 w, hcl, hnot⟩
  -- Uniform finiteness per pattern via Khovanskii bound + finite `Y.badSlice x`.
  have hBpat_fin : ∀ pat : Pattern, ∃ Kpat : ℕ, ∀ x : Fin n → ℝ,
      ({s : ℝ | Fin.snoc x s ∈ Bpat pat}).Finite ∧
      ({s : ℝ | Fin.snoc x s ∈ Bpat pat}).ncard ≤ Kpat := fun pat ↦ by
    obtain ⟨Kpat, hKpat⟩ := exists_khovanskii_jet_slice_bound (eqFam pat) (posFam pat)
    refine ⟨Kpat, fun x ↦ ?_⟩
    let eTot : Fin M ≃ Fin (n + ((1 + m) + m * D)) := (Fin.castOrderIso (by omega)).toEquiv
    let Wx : Set (Fin ((1 + m) + m * D) → ℝ) :=
      {u | (∀ i, evalExpPoly hr (eqFam pat i) (Fin.append x u ∘ eTot) = 0) ∧
        (∀ j, 0 < evalExpPoly hr (posFam pat j) (Fin.append x u ∘ eTot))}
    have himg_eq : (fun u : Fin ((1 + m) + m * D) → ℝ ↦ u 0) '' Wx =
        {s : ℝ | Fin.snoc x s ∈ Bpat pat} := by
      ext s
      simp only [Set.mem_image, Set.mem_ofPred_eq, Bpat, W, Wx]
      constructor
      · rintro ⟨u, hu, rfl⟩
        let v : Fin (m + m * D) → ℝ := fun a ↦ u ⟨a.val + 1, by omega⟩
        refine ⟨v, ?_⟩
        have heq : Fin.append (Fin.snoc x (u 0)) v ∘ eProj = Fin.append x u ∘ eTot := by
          ext idx
          simp only [Function.comp_apply]
          by_cases h1 : idx.val < n
          · have ha : eProj idx = Fin.castAdd (m + m * D) (⟨idx.val, h1⟩ : Fin n).castSucc :=
              Fin.ext rfl
            have hb : eTot idx = Fin.castAdd ((1 + m) + m * D) ⟨idx.val, h1⟩ := Fin.ext rfl
            rw [ha, hb, Fin.append_left, Fin.append_left, Fin.snoc_castSucc]
          · by_cases h2 : idx.val = n
            · have ha : eProj idx = Fin.castAdd (m + m * D) (Fin.last n) :=
                Fin.ext (by simp [eProj, h2])
              have hb : eTot idx = Fin.natAdd n (0 : Fin ((1 + m) + m * D)) :=
                Fin.ext (by simp [eTot, h2])
              rw [ha, hb, Fin.append_left, Fin.append_right, Fin.snoc_last]
            · have ha : eProj idx = Fin.natAdd (n + 1) ⟨idx.val - (n + 1), by omega⟩ :=
                Fin.ext (by simp [eProj]; omega)
              have hb : eTot idx = Fin.natAdd n ⟨idx.val - n, by omega⟩ :=
                Fin.ext (by simp [eTot]; omega)
              rw [ha, hb, Fin.append_right, Fin.append_right]
              dsimp only [v]
              congr 1; exact Fin.ext (by dsimp only; omega)
        rwa [heq]
      · rintro ⟨v, hv⟩
        let u : Fin ((1 + m) + m * D) → ℝ := fun a ↦
          if h0 : a.val = 0 then s else v ⟨a.val - 1, by omega⟩
        refine ⟨u, ?_, by simp [u]⟩
        have heq : Fin.append x u ∘ eTot = Fin.append (Fin.snoc x s) v ∘ eProj := by
          ext idx
          simp only [Function.comp_apply]
          by_cases h1 : idx.val < n
          · have ha : eTot idx = Fin.castAdd ((1 + m) + m * D) ⟨idx.val, h1⟩ := Fin.ext rfl
            have hb : eProj idx = Fin.castAdd (m + m * D) (⟨idx.val, h1⟩ : Fin n).castSucc :=
              Fin.ext rfl
            rw [ha, hb, Fin.append_left, Fin.append_left, Fin.snoc_castSucc]
          · by_cases h2 : idx.val = n
            · have ha : eTot idx = Fin.natAdd n (0 : Fin ((1 + m) + m * D)) :=
                Fin.ext (by simp [eTot, h2])
              have hb : eProj idx = Fin.castAdd (m + m * D) (Fin.last n) :=
                Fin.ext (by simp [eProj, h2])
              rw [ha, hb, Fin.append_right, Fin.append_left, Fin.snoc_last]
              simp [u]
            · have ha : eTot idx = Fin.natAdd n ⟨idx.val - n, by omega⟩ :=
                Fin.ext (by simp [eTot]; omega)
              have hb : eProj idx = Fin.natAdd (n + 1) ⟨idx.val - (n + 1), by omega⟩ :=
                Fin.ext (by simp [eProj]; omega)
              rw [ha, hb, Fin.append_right, Fin.append_right]
              have hne0 : idx.val - n ≠ 0 := by omega
              simp only [u, hne0, ↓reduceDIte]
              congr 1
        rwa [heq]
    rw [← himg_eq]
    exact ncard_le_of_finite_subset_image_connectedComponent (continuous_apply 0)
      (finite_badSlice_smoothCurvePiece Y x)
      (by rw [himg_eq]; exact fun s hs ↦ hBpat_bad pat x s hs) (hKpat x)
  choose Kpat hKpat using hBpat_fin
  let B : Set (Fin (n + 1) → ℝ) := ⋃ pat : Pattern, Bpat pat
  refine ⟨B, ∑ pat : Pattern, Kpat pat, IsExistentialDefinableIn.iUnion Bpat hBpat_ex,
    fun x ↦ ?_, fun x s₀ hs₀ ↦ ?_⟩
  · have hslice : {s : ℝ | Fin.snoc x s ∈ B} =
        ⋃ pat : Pattern, {s : ℝ | Fin.snoc x s ∈ Bpat pat} := by
      ext s; simp [B]
    rw [hslice]
    exact finite_iUnion_ncard_le _ Kpat fun pat ↦ hKpat pat x
  · -- Forward completeness: capture every `s₀ ∈ frontier (Y.projSlice x) ∩ (-1, 1)`.
    obtain ⟨hx_cube, σ, h, hσ, hh_an, hh0_cube, hh0_not, hh_locus, hΔ_bd, hG_bd, hB_bd⟩ :=
      hPuiseux x s₀ hs₀
    obtain ⟨cTail, hcTail⟩ := exists_jetTail_agreesToOrder_of_analyticAt D x s₀ hh_an
    set w : Fin M → ℝ := packJet x s₀ (h 0) cTail
    have hw_x : jetX w = x := jetX_packJet x s₀ (h 0) cTail
    have hw_s : jetS0 w = s₀ := jetS0_packJet x s₀ (h 0) cTail
    have hw_c : jetC0 w = h 0 := jetC0_packJet x s₀ (h 0) cTail
    have hbσ_ex : ∃ bσ : Bool, signVal bσ = σ := by
      rcases hσ with rfl | rfl
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
    obtain ⟨bσ, hbσ⟩ := hbσ_ex
    -- Barrier vanishes at `(x, s₀, h 0)` by continuity along the approaching curve.
    have hB_zero : evalExpPoly le_rfl B_Y (Fin.append (Fin.snoc x s₀) (h 0)) = 0 := by
      have htend_pt : Tendsto (fun t : ℝ ↦ Fin.append (Fin.snoc x (s₀ + σ * t ^ N)) (h t))
          (𝓝[>] (0 : ℝ)) (𝓝 (Fin.append (Fin.snoc x s₀) (h 0))) := by
        rw [tendsto_pi_nhds]
        intro a
        refine Fin.addCases (fun u ↦ ?_) (fun l ↦ ?_) a
        · refine Fin.lastCases ?_ (fun i ↦ ?_) u
          · simpa only [Fin.append_left, Fin.snoc_last] using
              tendsto_add_mul_pow_nhdsWithin s₀ σ hN
          · simp only [Fin.append_left, Fin.snoc_castSucc]; exact tendsto_const_nhds
        · simp only [Fin.append_right]
          exact ((continuous_apply l).continuousAt.tendsto.comp
            hh_an.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      have hH0 : ∀ i : Fin m,
          evalExpPoly le_rfl (Y.H i) (Fin.append (Fin.snoc x s₀) (h 0)) = 0 :=
        fun i ↦ tendsto_nhds_unique
          (((continuous_evalExpPoly le_rfl (Y.H i)).continuousAt
            (x := Fin.append (Fin.snoc x s₀) (h 0))).tendsto.comp htend_pt)
          (tendsto_const_nhds.congr' (hh_locus.mono fun t ht ↦ (ht.2.1 i).symm))
      have hF0 : ∀ a : Fin Y.q,
          evalExpPoly le_rfl (Y.F a) (Fin.append (Fin.snoc x s₀) (h 0)) = 0 := fun a ↦
        tendsto_nhds_unique
          (((continuous_evalExpPoly le_rfl (Y.F a)).continuousAt
            (x := Fin.append (Fin.snoc x s₀) (h 0))).tendsto.comp htend_pt)
          (tendsto_const_nhds.congr' (hh_locus.mono fun t ht ↦ (ht.2.2.2.1 a).symm))
      have hG_ge : ∀ b : Fin Y.r,
          0 ≤ evalExpPoly le_rfl (Y.G b) (Fin.append (Fin.snoc x s₀) (h 0)) := fun b ↦
        ge_of_tendsto
          (((continuous_evalExpPoly le_rfl (Y.G b)).continuousAt
            (x := Fin.append (Fin.snoc x s₀) (h 0))).tendsto.comp htend_pt)
          (hh_locus.mono fun t ht ↦ (ht.2.2.2.2 b).le)
      simp only [B_Y, evalExpPoly_def, map_mul, map_prod]
      rw [mul_eq_zero, Finset.prod_eq_zero_iff]
      by_cases hopen : Fin.append (Fin.snoc x s₀) (h 0) ∈ wOpenCube ((n + 1) + m)
      · by_cases hΔ0 :
            evalExpPoly le_rfl (fiberJacDet Y.H) (Fin.append (Fin.snoc x s₀) (h 0)) = 0
        · exact Or.inl hΔ0
        · right
          have hnotG : ¬ ∀ b : Fin Y.r,
              0 < evalExpPoly le_rfl (Y.G b) (Fin.append (Fin.snoc x s₀) (h 0)) := fun hG ↦
            hh0_not ⟨hopen, hH0, hΔ0, hF0, hG⟩
          push Not at hnotG
          obtain ⟨b, hb_le⟩ := hnotG
          refine ⟨Fin.castAdd m b, Finset.mem_univ _, ?_⟩
          have hb_eq : evalExpPoly le_rfl (Y.G b) (Fin.append (Fin.snoc x s₀) (h 0)) = 0 :=
            le_antisymm hb_le (hG_ge b)
          simpa only [Gext, Fin.addCases_left, evalExpPoly_def] using hb_eq
      · right
        have hnot_h0 : ¬ h 0 ∈ wOpenCube m := fun hh0_open ↦ by
          apply hopen
          rw [openUnitCube_append_iff]
          refine ⟨?_, hh0_open⟩
          rw [mem_wUnitCube_iff]
          intro u
          refine Fin.lastCases (by simpa using hs₀.2) (fun i ↦ ?_) u
          simpa using mem_wUnitCube_iff.mp hx_cube i
        rw [mem_wUnitCube_iff] at hnot_h0
        push Not at hnot_h0
        obtain ⟨l, hl_not⟩ := hnot_h0
        have hl_cc := mem_unitCube_iff.mp hh0_cube l
        have hsq : 1 - (h 0 l) ^ 2 = 0 := by
          have : h 0 l = -1 ∨ h 0 l = 1 := by
            rcases eq_or_lt_of_le hl_cc.1 with h1 | h1
            · exact Or.inl h1.symm
            · exact Or.inr (le_antisymm hl_cc.2 (hl_not h1))
          rcases this with h1 | h1 <;> rw [h1] <;> ring
        refine ⟨Fin.natAdd Y.r l, Finset.mem_univ _, ?_⟩
        simpa only [Gext, Fin.addCases_right, evalExpPoly_def, map_sub, map_one, map_pow,
          MvPolynomial.eval_X, Sum.elim_inl, Fin.append_right] using hsq
    -- Extract leading orders for `fiberJacDet Y.H` and every `Gext idx`.
    obtain ⟨kΔ, hkΔ_prev, hkΔ_ne⟩ :=
      exists_jetCoeffPoly_ne_zero_of_eventually_ge_pow hN hD_E σ (fiberJacDet Y.H) w hcTail
        (by simpa only [hw_x, hw_s] using hΔ_bd)
    let valΔ : ℝ :=
      evalExpPoly hr (jetCoeffPoly n m N D σ (fiberJacDet Y.H) ⟨kΔ.val, by omega⟩) w
    let bΔ : Bool := decide (0 < valΔ)
    have hbΔ_pos : 0 < signVal bΔ * valΔ := by
      by_cases hv : 0 < valΔ
      · dsimp only [bΔ, signVal]; rw [decide_eq_true hv]; simp [hv]
      · have hneg : valΔ < 0 := lt_of_le_of_ne (not_lt.mp hv) hkΔ_ne
        dsimp only [bΔ, signVal]; rw [decide_eq_false hv]; simp; linarith
    have hkG_ex : ∀ idx : Fin (Y.r + m), ∃ k : Fin (E + 1),
        (∀ j : Fin (D + 1), j.val < k.val →
          evalExpPoly hr (jetCoeffPoly n m N D σ (Gext idx) j) w = 0) ∧
        0 < evalExpPoly hr (jetCoeffPoly n m N D σ (Gext idx) ⟨k.val, by omega⟩) w := by
      intro idx
      refine Fin.addCases (fun b ↦ ?_) (fun l ↦ ?_) idx
      · refine exists_jetCoeffPoly_pos_of_eventually_pos_ge_pow hN hD_E σ
          (Gext (Fin.castAdd m b)) w hcTail ?_ ?_
        · simpa only [hw_x, hw_s, Gext, Fin.addCases_left] using
            hh_locus.mono fun t ht ↦ ht.2.2.2.2 b
        · simpa only [hw_x, hw_s, Gext, Fin.addCases_left] using hG_bd b
      · refine exists_jetCoeffPoly_pos_of_eventually_pos_ge_pow hN hD_E σ
          (Gext (Fin.natAdd Y.r l)) w hcTail ?_ ?_
        · refine hh_locus.mono fun t ht ↦ ?_
          have hl := mem_wUnitCube_iff.mp (openUnitCube_append_iff.mp ht.1).2 l
          simp only [hw_x, hw_s, Gext, Fin.addCases_right, evalExpPoly_def, map_sub, map_one,
            map_pow, MvPolynomial.eval_X, Sum.elim_inl, Fin.append_right]
          nlinarith [hl.1, hl.2]
        · simpa only [hw_x, hw_s, Gext, Fin.addCases_right, evalExpPoly_def, map_sub, map_one,
            map_pow, MvPolynomial.eval_X, Sum.elim_inl, Fin.append_right] using hB_bd l
    choose kG hkG_prev hkG_pos using hkG_ex
    let κ : Fin m → Fin 3 := fun l ↦
      if h 0 l = -1 then 0 else if h 0 l = 1 then 1 else 2
    let pat : Pattern := (bσ, bΔ, kΔ, kG, κ)
    refine Set.mem_iUnion.mpr ⟨pat, ?_⟩
    let v : Fin (m + m * D) → ℝ := fun a ↦ w (eProj.symm (Fin.natAdd (n + 1) a))
    have hweq : Fin.append (Fin.snoc x s₀) v ∘ eProj = w := by
      ext idx
      simp only [Function.comp_apply]
      by_cases h1 : idx.val < n
      · have ha : eProj idx = Fin.castAdd (m + m * D) (⟨idx.val, h1⟩ : Fin n).castSucc :=
          Fin.ext rfl
        rw [ha, Fin.append_left, Fin.snoc_castSucc, ← hw_x]
        congr 1
      · by_cases h2 : idx.val = n
        · have ha : eProj idx = Fin.castAdd (m + m * D) (Fin.last n) :=
            Fin.ext (by simp [eProj, h2])
          rw [ha, Fin.append_left, Fin.snoc_last, ← hw_s]
          change w (Fin.castAdd (m * D) (Fin.castAdd m (Fin.last n))) = w idx
          congr 1; exact Fin.ext h2.symm
        · have ha : eProj idx = Fin.natAdd (n + 1) ⟨idx.val - (n + 1), by omega⟩ :=
            Fin.ext (by simp [eProj]; omega)
          rw [ha, Fin.append_right]
          dsimp only [v]
          rw [← ha, Equiv.symm_apply_apply]
    refine ⟨v, ?_⟩
    rw [(show Fin.append (Fin.snoc x s₀) v ∘ eProj ∈ W pat ↔ w ∈ W pat by rw [hweq])]
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · rcases i with l | _ | ⟨i, k⟩ | ⟨a, k⟩ | j | ⟨idx, j⟩
      · have hcl : w (Fin.castAdd (m * D) (Fin.natAdd (n + 1) l)) = h 0 l := by
          rw [← hw_c]; rfl
        by_cases hneg1 : h 0 l = -1
        · have hκ0 : κ l = 0 := by simp [κ, hneg1]
          simp only [eqFam, pat, Sum.elim_inl, hκ0, ↓reduceIte, cVar, evalExpPoly_def, map_add,
            map_one, MvPolynomial.eval_X, hcl, hneg1]
          ring
        · by_cases hpos1 : h 0 l = 1
          · have hκ1 : κ l = 1 := by simp [κ, hpos1]; norm_num
            have h1ne0 : (1 : Fin 3) ≠ 0 := by decide
            simp only [eqFam, pat, Sum.elim_inl, hκ1, h1ne0, ↓reduceIte,
              cVar, evalExpPoly_def, map_sub, map_one, MvPolynomial.eval_X, hcl, hpos1]
            ring
          · have hκ2 : κ l = 2 := by simp [κ, hneg1, hpos1]
            simp only [eqFam, pat, Sum.elim_inl, hκ2, show (2 : Fin 3) ≠ 0 by decide,
              show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte, evalExpPoly_def, map_zero]
      · simp only [eqFam, pat, Sum.elim_inr, Sum.elim_inl]
        rw [evalExpPoly_embedBasePoly, hw_x, hw_s, hw_c]
        exact hB_zero
      · simpa only [eqFam, pat, Sum.elim_inr, Sum.elim_inl, hbσ] using
          jetCoeffPoly_eq_zero_of_eventually_eq_zero hN σ (Y.H i) w hcTail
            (by simpa only [hw_x, hw_s] using hh_locus.mono fun t ht ↦ ht.2.1 i) k
      · simpa only [eqFam, pat, Sum.elim_inr, Sum.elim_inl, hbσ] using
          jetCoeffPoly_eq_zero_of_eventually_eq_zero hN σ (Y.F a) w hcTail
            (by simpa only [hw_x, hw_s] using hh_locus.mono fun t ht ↦ ht.2.2.2.1 a) k
      · simp only [eqFam, pat, Sum.elim_inr, Sum.elim_inl, hbσ]
        split_ifs with hlt
        · exact hkΔ_prev j hlt
        · simp [evalExpPoly_def]
      · simp only [eqFam, pat, Sum.elim_inr, hbσ]
        split_ifs with hlt
        · exact hkG_prev idx j hlt
        · simp [evalExpPoly_def]
    · rcases j with i | _ | l | _ | idx
      · have hxi : w (Fin.castAdd (m * D) (Fin.castAdd m i.castSucc)) = x i := by
          rw [← hw_x]; rfl
        have hxi_cube := mem_wUnitCube_iff.mp hx_cube i
        simp only [posFam, pat, Sum.elim_inl, xVar, evalExpPoly_def, map_sub, map_one, map_pow,
          MvPolynomial.eval_X, hxi]
        nlinarith [hxi_cube.1, hxi_cube.2]
      · simp only [posFam, pat, Sum.elim_inr, Sum.elim_inl, sVar, evalExpPoly_def, map_sub,
          map_one, map_pow, MvPolynomial.eval_X, show w (Fin.castAdd (m * D)
            (Fin.castAdd m (Fin.last n))) = s₀ from hw_s]
        nlinarith [hs₀.2.1, hs₀.2.2]
      · have hcl : w (Fin.castAdd (m * D) (Fin.natAdd (n + 1) l)) = h 0 l := by
          rw [← hw_c]; rfl
        simp only [posFam, pat, Sum.elim_inr, Sum.elim_inl]
        split_ifs with hκ2
        · have hne1 : h 0 l ≠ -1 ∧ h 0 l ≠ 1 := by
            constructor
            · intro heq; simp [κ, heq] at hκ2
            · intro heq; simp [κ, heq] at hκ2; norm_num at hκ2
          have hl_cc := mem_unitCube_iff.mp hh0_cube l
          have hl_oo : -1 < h 0 l ∧ h 0 l < 1 :=
            ⟨lt_of_le_of_ne hl_cc.1 hne1.1.symm, lt_of_le_of_ne hl_cc.2 hne1.2⟩
          simp only [cVar, evalExpPoly_def, map_sub, map_one, map_pow, MvPolynomial.eval_X,
            Sum.elim_inl, hcl]
          nlinarith [hl_oo.1, hl_oo.2]
        · simp [evalExpPoly_def]
      · simp only [posFam, pat, Sum.elim_inr, Sum.elim_inl, hbσ, evalExpPoly_def, map_mul,
          MvPolynomial.eval_C]
        simpa only [valΔ, evalExpPoly_def] using hbΔ_pos
      · simpa only [posFam, pat, Sum.elim_inr, hbσ] using hkG_pos idx

/-! ### Section 4: Complement Closure and Model Completeness of `ℝ_rexp` -/

private lemma frontier_iUnion_fin_subset_rexp {L : ℕ} {X : Type*}
    [TopologicalSpace X] (A : Fin L → Set X) :
    frontier (⋃ i, A i) ⊆ ⋃ i, frontier (A i) := by
  classical
  have hsub : ∀ s : Finset (Fin L),
      frontier (⋃ i ∈ s, A i) ⊆ ⋃ i ∈ s, frontier (A i) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have heq : (⋃ i ∈ insert a s, A i) = A a ∪ ⋃ i ∈ s, A i := by ext x; simp
      rw [heq]
      refine (frontier_union_subset (A a) _).trans ?_
      intro x hx
      rcases hx with h1 | h2
      · exact Set.mem_iUnion₂.mpr ⟨a, Finset.mem_insert_self a s, h1.1⟩
      · obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (ih h2.2)
        exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem hi, hxi⟩
  simpa using hsub Finset.univ

private theorem exists_frontier_capture_of_isBasicExpOpenCubeSet {n m : ℕ}
    (X : Set (Fin ((n + 1) + m) → ℝ)) (hX : IsBasicExpOpenCubeSet X) :
    let E : Set (Fin (n + 1) → ℝ) := {z | ∃ y : Fin m → ℝ, Fin.append z y ∈ X}
    ∃ (B : Set (Fin (n + 1) → ℝ)) (K : ℕ),
      IsExistentialDefinableIn rexpFunctionFamily B ∧
      (∀ x : Fin n → ℝ, ({s : ℝ | Fin.snoc x s ∈ B}).Finite ∧
        ({s : ℝ | Fin.snoc x s ∈ B}).ncard ≤ K) ∧
      (∀ x : Fin n → ℝ, frontier {s : ℝ | Fin.snoc x s ∈ E} ∩ Set.Ioo (-1 : ℝ) 1 ⊆
        {s : ℝ | Fin.snoc x s ∈ B}) := by
  intro E
  obtain ⟨B₀, K₀, L, Y, hB₀_ex, hB₀_fin, hprop, hE_eq⟩ :=
    exists_smoothCurve_decomp_of_isBasicExpOpenCubeSet hX
  choose BY KY hBY_ex hBY_fin hBY_fr using fun l : Fin L ↦
    exists_frontier_capture_smoothCurvePiece (Y l) (hprop l)
  let B : Set (Fin (n + 1) → ℝ) := B₀ ∪ ⋃ l : Fin L, BY l
  refine ⟨B, K₀ + ∑ l : Fin L, KY l,
    hB₀_ex.union (IsExistentialDefinableIn.iUnion BY hBY_ex), fun x ↦ ?_, fun x s hs ↦ ?_⟩
  · have hslice : {s : ℝ | Fin.snoc x s ∈ B} =
        {s : ℝ | Fin.snoc x s ∈ B₀} ∪ ⋃ l : Fin L, {s : ℝ | Fin.snoc x s ∈ BY l} := by
      ext s; simp [B]
    rw [hslice]
    have hU := finite_iUnion_ncard_le (fun l ↦ {s : ℝ | Fin.snoc x s ∈ BY l}) KY
      (fun l ↦ hBY_fin l x)
    exact ⟨(hB₀_fin x).1.union hU.1,
      (Set.ncard_union_le _ _).trans (Nat.add_le_add (hB₀_fin x).2 hU.2)⟩
  · have hEs : {t : ℝ | Fin.snoc x t ∈ E} =
        {t : ℝ | Fin.snoc x t ∈ B₀} ∪ ⋃ l : Fin L, (Y l).projSlice x := by
      ext t
      change Fin.snoc x t ∈ {z | ∃ y : Fin m → ℝ, Fin.append z y ∈ X} ↔ _
      rw [hE_eq]
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq]
      rfl
    rw [hEs] at hs
    rcases frontier_union_subset _ _ hs.1 with h0 | hU
    · have hcl : s ∈ {t : ℝ | Fin.snoc x t ∈ B₀} := by
        rw [← (hB₀_fin x).1.isClosed.closure_eq]; exact h0.1.1
      exact Or.inl hcl
    · obtain ⟨l, hl⟩ := Set.mem_iUnion.mp (frontier_iUnion_fin_subset_rexp _ hU.2)
      exact Or.inr (Set.mem_iUnion.mpr ⟨l, hBY_fr l x ⟨hl, hs.2⟩⟩)

@[expose] public section

/-- **Complement Closure of Existentially `rexp`-Definable Sets**: the complement of every
existentially definable subset of `ℝ^n` in `realExpansion rexpFunctionFamily` is again
existentially definable. -/
theorem isExistentialDefinableIn_rexp_compl (n : ℕ) (S : Set (Fin n → ℝ))
    (hS : IsExistentialDefinableIn rexpFunctionFamily S) :
    IsExistentialDefinableIn rexpFunctionFamily Sᶜ :=
  isExistentialDefinableIn_rexp_compl_of_openCube_frontier
    (fun _ _ X hX ↦ exists_frontier_capture_of_isBasicExpOpenCubeSet X hX) n S hS

/-- **Existential Elimination for `ℝ_rexp`**: every `ℝ`-definable subset of `ℝ^n` in
`realExpansion rexpFunctionFamily` is existentially definable. -/
theorem hasExistentialDefinableElimination_rexp :
    HasExistentialDefinableElimination rexpFunctionFamily :=
  hasExistentialDefinableElimination_iff_compl_closed.mpr isExistentialDefinableIn_rexp_compl

/-- **Model Completeness of `ℝ_rexp`** (Wilkie / Gabrielov): the first-order theory of the real
ordered field expanded by the restricted exponential function `exp|_{[-1, 1]}` is model
complete. -/
theorem isModelComplete_rexp :
    (realExpansionTheory rexpFunctionFamily).IsModelComplete :=
  isModelComplete_realExpansionTheory_of_hasExistentialDefinableElimination
    hasExistentialDefinableElimination_rexp

end

end Real
