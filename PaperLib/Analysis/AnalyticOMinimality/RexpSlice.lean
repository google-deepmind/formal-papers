/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.AnalyticUniform
public import PaperLib.Analysis.AnalyticOMinimality.RexpCutting
public import PaperLib.Analysis.AnalyticOMinimality.RexpFamily

import PaperLib.Analysis.AnalyticOMinimality.Monotonicity
import PaperLib.ModelTheory.Geometric.OMinimal.IntervalAlgebra

/-!
# Left-Specialization, Lexicographic Selection, and Finiteness of Bad Slices in `ℝ_{rexp}`

Provides the o-minimal slice and selection toolkit for `Real.SmoothCurvePiece`:

1. `Real.specializeLeftExpPoly`: fixes the first `n` variables (and exponentials) of an
   exponential polynomial on `Fin (n + k)` with exponentials on `Fin (n + r)` (`r ≤ k`) without
   increasing total degree, giving `Real.exists_uniform_finite_nsFiber`.
2. Definability combinators in `Real.anDivOMinimalStructure` and a definable lexicographic minimum
   selector (`Real.lexMin`) on finite fibers.
3. Piecewise continuous graph decomposition of finite-fiber 1D definable sets on open intervals,
   proving `Real.finite_badSlice_smoothCurvePiece`.
-/

@[expose] public section

open Filter Set Topology
open scoped Matrix

namespace Real

open FirstOrder.Language

/-! ### Section 1: Left-Specialization of Exponential Polynomials and Smooth-Curve Slices -/

/-- Specialize the first `n` variables (and their exponentials) of an exponential polynomial on
`Fin (n + k)` with exponentials on `Fin (n + r)` (`r ≤ k`) at a fixed parameter `x : Fin n → ℝ`. -/
noncomputable def specializeLeftExpPoly {n k r : ℕ} (x : Fin n → ℝ) :
    MvPolynomial (Fin (n + k) ⊕ Fin (n + r)) ℝ →ₐ[ℝ]
      MvPolynomial (Fin k ⊕ Fin r) ℝ :=
  MvPolynomial.aeval
    (Sum.elim
      (Fin.addCases (fun i ↦ MvPolynomial.C (x i)) (fun j ↦ MvPolynomial.X (Sum.inl j)))
      (Fin.addCases (fun i ↦ MvPolynomial.C (Real.exp (x i)))
        (fun j ↦ MvPolynomial.X (Sum.inr j))))

lemma evalExpPoly_specializeLeftExpPoly {n k r : ℕ} (hr : r ≤ k) (x : Fin n → ℝ)
    (P : MvPolynomial (Fin (n + k) ⊕ Fin (n + r)) ℝ) (w : Fin k → ℝ) :
    evalExpPoly hr (specializeLeftExpPoly x P) w =
      evalExpPoly (Nat.add_le_add_left hr n) P (Fin.append x w) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [specializeLeftExpPoly, evalExpPoly_C]
  | add p q ihp ihq =>
    simp only [specializeLeftExpPoly, map_add, evalExpPoly_add] at ihp ihq ⊢
    rw [ihp, ihq]
  | mul_X p s ihp =>
    simp only [specializeLeftExpPoly, map_mul, evalExpPoly_mul] at ihp ⊢
    rw [ihp]
    congr 1
    rcases s with idx | idx
    · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx <;>
        simp [evalExpPoly_C, evalExpPoly_X_inl]
    · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
      · simp only [MvPolynomial.aeval_X, Sum.elim_inr, Fin.addCases_left, evalExpPoly_C,
          evalExpPoly_X_inr]
        congr 1
        have hidx : (⟨(Fin.castAdd r i).val,
            lt_of_lt_of_le (Fin.castAdd r i).isLt (Nat.add_le_add_left hr n)⟩ : Fin (n + k)) =
            Fin.castAdd k i := by ext; rfl
        rw [hidx, Fin.append_left]
      · simp only [MvPolynomial.aeval_X, Sum.elim_inr, Fin.addCases_right, evalExpPoly_X_inr]
        congr 1
        have hidx : (⟨(Fin.natAdd n j).val,
            lt_of_lt_of_le (Fin.natAdd n j).isLt (Nat.add_le_add_left hr n)⟩ : Fin (n + k)) =
            Fin.natAdd n ⟨j.val, lt_of_lt_of_le j.isLt hr⟩ := by ext; simp
        rw [hidx, Fin.append_right]

lemma totalDegree_specializeLeftExpPoly_le {n k r : ℕ} (x : Fin n → ℝ)
    (P : MvPolynomial (Fin (n + k) ⊕ Fin (n + r)) ℝ) :
    (specializeLeftExpPoly x P).totalDegree ≤ P.totalDegree := by
  classical
  let φ : Fin (n + k) ⊕ Fin (n + r) → MvPolynomial (Fin k ⊕ Fin r) ℝ :=
    Sum.elim
      (Fin.addCases (fun i ↦ MvPolynomial.C (x i)) (fun j ↦ MvPolynomial.X (Sum.inl j)))
      (Fin.addCases (fun i ↦ MvPolynomial.C (Real.exp (x i)))
        (fun j ↦ MvPolynomial.X (Sum.inr j)))
  have hdeg_φ : ∀ s, (φ s).totalDegree ≤ 1 := fun s ↦ by
    rcases s with idx | idx <;>
      refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) idx <;>
      simp [φ, MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  change (MvPolynomial.aeval φ P).totalDegree ≤ P.totalDegree
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd ↦ ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ s, (φ s ^ d s).totalDegree
      ≤ ∑ s, d s * (φ s).totalDegree :=
        Finset.sum_le_sum fun s _ ↦ MvPolynomial.totalDegree_pow (φ s) (d s)
    _ ≤ ∑ s, d s * 1 :=
        Finset.sum_le_sum fun s _ ↦ Nat.mul_le_mul_left (d s) (hdeg_φ s)
    _ = d.sum (fun _ e ↦ e) := by simp [Finsupp.sum_fintype]
    _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hd

lemma partialExpPoly_specializeLeftExpPoly {n k : ℕ} (x : Fin n → ℝ) (j : Fin k)
    (P : MvPolynomial (Fin (n + k) ⊕ Fin (n + k)) ℝ) :
    partialExpPoly j (specializeLeftExpPoly x P) =
      specializeLeftExpPoly x (partialExpPoly (Fin.natAdd n j) P) := by
  have hadd : ∀ A B : MvPolynomial (Fin (n + k) ⊕ Fin (n + k)) ℝ,
      specializeLeftExpPoly x (A + B) =
        specializeLeftExpPoly x A + specializeLeftExpPoly x B :=
    fun A B ↦ map_add _ A B
  have hmul : ∀ A B : MvPolynomial (Fin (n + k) ⊕ Fin (n + k)) ℝ,
      specializeLeftExpPoly x (A * B) =
        specializeLeftExpPoly x A * specializeLeftExpPoly x B :=
    fun A B ↦ map_mul _ A B
  induction P using MvPolynomial.induction_on with
  | C c => simp [specializeLeftExpPoly, partialExpPoly_def]
  | add p q ihp ihq => rw [hadd, partialExpPoly_add, partialExpPoly_add, hadd, ihp, ihq]
  | mul_X p s ihp =>
    rw [hmul, partialExpPoly_mul, partialExpPoly_mul, hadd, hmul, hmul, ihp]
    have hX : partialExpPoly j (specializeLeftExpPoly x (MvPolynomial.X s)) =
        specializeLeftExpPoly x (partialExpPoly (Fin.natAdd n j) (MvPolynomial.X s)) := by
      have hnat : (⟨(Fin.natAdd n j).val, lt_of_lt_of_le (Fin.natAdd n j).isLt le_rfl⟩ :
          Fin (n + k)) = Fin.natAdd n j := by ext; rfl
      rcases s with idx | idx
      · refine Fin.addCases (fun i ↦ ?_) (fun j' ↦ ?_) idx
        · have hne : Fin.castAdd k i ≠ Fin.natAdd n j := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp [specializeLeftExpPoly, partialExpPoly_def, MvPolynomial.pderiv_X, hne]
        · by_cases hjj : j' = j
          · subst hjj; simp [specializeLeftExpPoly, partialExpPoly_def, MvPolynomial.pderiv_X]
          · have hne : Fin.natAdd n j' ≠ Fin.natAdd n j := fun h ↦
              hjj (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
            simp [specializeLeftExpPoly, partialExpPoly_def, MvPolynomial.pderiv_X, hjj, hne]
      · rw [partialExpPoly_def, partialExpPoly_def]
        simp only [Fin.is_lt, ↓reduceDIte, hnat, Fin.eta]
        refine Fin.addCases (fun i ↦ ?_) (fun j' ↦ ?_) idx
        · have hne : Fin.castAdd k i ≠ Fin.natAdd n j := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp [specializeLeftExpPoly, MvPolynomial.pderiv_X, hne]
        · by_cases hjj : j' = j
          · subst hjj; simp [specializeLeftExpPoly, MvPolynomial.pderiv_X]
          · have hne : Fin.natAdd n j' ≠ Fin.natAdd n j := fun h ↦
              hjj (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
            simp [specializeLeftExpPoly, MvPolynomial.pderiv_X, hjj, hne]
    rw [hX]

/-- The `(s, y)`-slice of a `SmoothCurvePiece n m` at parameter `x : Fin n → ℝ`. -/
def SmoothCurvePiece.slice {n m : ℕ} (Y : SmoothCurvePiece n m) (x : Fin n → ℝ) :
    Set (ℝ × (Fin m → ℝ)) :=
  {p | Fin.append (Fin.snoc x p.1) p.2 ∈ Y.locus}

/-- The projected `s`-slice of a `SmoothCurvePiece n m` at parameter `x : Fin n → ℝ`. -/
def SmoothCurvePiece.projSlice {n m : ℕ} (Y : SmoothCurvePiece n m) (x : Fin n → ℝ) : Set ℝ :=
  {s | ∃ y : Fin m → ℝ, Fin.append (Fin.snoc x s) y ∈ Y.locus}

/-- The bad `s`-slice values of `Y` at `x`: values `s₀` admitting a limit point `(s₀, c₀)` in the
closure of `Y.slice x` that does not belong to `Y.slice x`. -/
def SmoothCurvePiece.badSlice {n m : ℕ} (Y : SmoothCurvePiece n m) (x : Fin n → ℝ) : Set ℝ :=
  {s₀ | ∃ c₀ : Fin m → ℝ, (s₀, c₀) ∈ closure (Y.slice x) ∧ (s₀, c₀) ∉ Y.slice x}

/-- The nonsingular `y`-fiber of the `m × m` defining system `Y.H` above `z : Fin (n + 1) → ℝ`. -/
def SmoothCurvePiece.nsFiber {n m : ℕ} (Y : SmoothCurvePiece n m) (z : Fin (n + 1) → ℝ) :
    Set (Fin m → ℝ) :=
  {y | (∀ i : Fin m, evalExpPoly le_rfl (Y.H i) (Fin.append z y) = 0) ∧
    evalExpPoly le_rfl (fiberJacDet Y.H) (Fin.append z y) ≠ 0}

@[simp] lemma SmoothCurvePiece.mem_slice_iff {n m : ℕ} (Y : SmoothCurvePiece n m)
    (x : Fin n → ℝ) (p : ℝ × (Fin m → ℝ)) :
    p ∈ Y.slice x ↔ Fin.append (Fin.snoc x p.1) p.2 ∈ Y.locus := Iff.rfl

@[simp] lemma SmoothCurvePiece.mem_projSlice_iff {n m : ℕ} (Y : SmoothCurvePiece n m)
    (x : Fin n → ℝ) (s : ℝ) :
    s ∈ Y.projSlice x ↔ ∃ y : Fin m → ℝ, Fin.append (Fin.snoc x s) y ∈ Y.locus := Iff.rfl

@[simp] lemma SmoothCurvePiece.mem_badSlice_iff {n m : ℕ} (Y : SmoothCurvePiece n m)
    (x : Fin n → ℝ) (s₀ : ℝ) :
    s₀ ∈ Y.badSlice x ↔
      ∃ c₀ : Fin m → ℝ, (s₀, c₀) ∈ closure (Y.slice x) ∧ (s₀, c₀) ∉ Y.slice x := Iff.rfl

@[simp] lemma SmoothCurvePiece.mem_nsFiber_iff {n m : ℕ} (Y : SmoothCurvePiece n m)
    (z : Fin (n + 1) → ℝ) (y : Fin m → ℝ) :
    y ∈ Y.nsFiber z ↔
      (∀ i : Fin m, evalExpPoly le_rfl (Y.H i) (Fin.append z y) = 0) ∧
      evalExpPoly le_rfl (fiberJacDet Y.H) (Fin.append z y) ≠ 0 := Iff.rfl

/-- Uniform Khovanskii finiteness of the nonsingular fibers `Y.nsFiber z` of any
`SmoothCurvePiece n m`. -/
theorem exists_uniform_finite_nsFiber {n m : ℕ} (Y : SmoothCurvePiece n m) :
    ∃ K : ℕ, ∀ z : Fin (n + 1) → ℝ, (Y.nsFiber z).Finite ∧ (Y.nsFiber z).ncard ≤ K := by
  let d : ℕ := Finset.univ.sup fun i : Fin m ↦ (Y.H i).totalDegree
  obtain ⟨K, hK⟩ := exists_khovanskii_nonsingular_bound m m d le_rfl
  refine ⟨K, fun z ↦ ?_⟩
  let Hz : Fin m → MvPolynomial (Fin m ⊕ Fin m) ℝ := fun i ↦ specializeLeftExpPoly z (Y.H i)
  have hdeg : ∀ i, (Hz i).totalDegree ≤ d := fun i ↦
    (totalDegree_specializeLeftExpPoly_le z (Y.H i)).trans
      (Finset.le_sup (f := fun i : Fin m ↦ (Y.H i).totalDegree) (Finset.mem_univ i))
  have hZeq : {y : Fin m → ℝ | (∀ i, evalExpPoly le_rfl (Hz i) y = 0) ∧
        (expJacobian le_rfl Hz y).det ≠ 0} = Y.nsFiber z := by
    ext y
    simp only [Set.mem_ofPred_eq, SmoothCurvePiece.mem_nsFiber_iff, Hz,
      evalExpPoly_specializeLeftExpPoly]
    refine and_congr_right fun _ ↦ ?_
    have hdet : (expJacobian le_rfl Hz y).det =
        evalExpPoly le_rfl (fiberJacDet Y.H) (Fin.append z y) := by
      rw [fiberJacDet_def, evalExpPoly_def]
      let M : Matrix (Fin m) (Fin m)
          (MvPolynomial (Fin ((n + 1) + m) ⊕ Fin ((n + 1) + m)) ℝ) :=
        fun i j ↦ partialExpPoly (Fin.natAdd (n + 1) j) (Y.H i)
      change (expJacobian le_rfl Hz y).det =
        (MvPolynomial.eval (Sum.elim (Fin.append z y)
          (fun j : Fin ((n + 1) + m) ↦ Real.exp (Fin.append z y j)))) (Matrix.det M)
      rw [RingHom.map_det]
      congr 1
      ext i j
      change evalExpPoly le_rfl (partialExpPoly j (specializeLeftExpPoly z (Y.H i))) y =
        evalExpPoly le_rfl (partialExpPoly (Fin.natAdd (n + 1) j) (Y.H i)) (Fin.append z y)
      rw [partialExpPoly_specializeLeftExpPoly, evalExpPoly_specializeLeftExpPoly]
    rw [hdet]
  rw [← hZeq]
  exact hK Hz hdeg

/-! ### Section 2: `anDivOMinimalStructure` Combinators and Lexicographic Selection -/

/-- Finite indexed intersection preserves definability in `Real.anDivOMinimalStructure`. -/
lemma isDefinable_iInter_anDiv {ι : Type*} [Finite ι] {k : ℕ}
    (A : ι → Set (Fin k → ℝ))
    (hA : ∀ i, Real.anDivOMinimalStructure.IsDefinable (A i)) :
    Real.anDivOMinimalStructure.IsDefinable (⋂ i, A i) := by
  classical
  let _ := Fintype.ofFinite ι
  have hbi : ∀ s : Finset ι, Real.anDivOMinimalStructure.IsDefinable (⋂ i ∈ s, A i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact (Real.OMinimalStructure.IsDefinable.univ Real.anDivOMinimalStructure k).of_eq
        (by ext; simp)
    | insert a s _ ih =>
      exact ((hA a).inter ih).of_eq (by ext z; simp)
  exact (hbi Finset.univ).of_eq (by ext z; simp)

/-- Finite indexed union preserves definability in `Real.anDivOMinimalStructure`. -/
lemma isDefinable_iUnion_anDiv {ι : Type*} [Finite ι] {k : ℕ}
    (A : ι → Set (Fin k → ℝ))
    (hA : ∀ i, Real.anDivOMinimalStructure.IsDefinable (A i)) :
    Real.anDivOMinimalStructure.IsDefinable (⋃ i, A i) :=
  (isDefinable_iInter_anDiv (fun i ↦ (A i)ᶜ) fun i ↦ (hA i).compl).compl.of_eq
    (by ext z; simp)

/-- Universal quantification over trailing `m` coordinates preserves `anDiv`-definability. -/
lemma isDefinable_forall_append_anDiv {k m : ℕ} {A : Set (Fin (k + m) → ℝ)}
    (hA : Real.anDivOMinimalStructure.IsDefinable A) :
    Real.anDivOMinimalStructure.IsDefinable
      {x : Fin k → ℝ | ∀ y : Fin m → ℝ, Fin.append x y ∈ A} :=
  hA.compl.exists_append.compl.of_eq (by ext x; simp)

/-- Fixing the first `k` coordinates at `x : Fin k → ℝ` preserves `anDiv`-definability. -/
lemma isDefinable_fixLeft_anDiv {k m : ℕ} {A : Set (Fin (k + m) → ℝ)}
    (hA : Real.anDivOMinimalStructure.IsDefinable A) (x : Fin k → ℝ) :
    Real.anDivOMinimalStructure.IsDefinable {y : Fin m → ℝ | Fin.append x y ∈ A} := by
  let D := Real.anDivOMinimalStructure
  let swap : Fin (k + m) → Fin (m + k) :=
    Fin.addCases (fun i ↦ Fin.natAdd m i) (fun j ↦ Fin.castAdd k j)
  have h1 : D.IsDefinable {w : Fin (m + k) → ℝ | w ∘ swap ∈ A} := hA.preimage_coord swap
  have h2 : D.IsDefinable
      (⋂ i : Fin k, {w : Fin (m + k) → ℝ | w (Fin.natAdd m i) = x i}) :=
    isDefinable_iInter_anDiv _ fun i ↦
      (Real.OMinimalStructure.IsDefinable.poly_zero D
        (MvPolynomial.X (Fin.natAdd m i) - MvPolynomial.C (x i))).of_eq
        (by ext w; simp [sub_eq_zero])
  refine (h1.inter h2).exists_append.of_eq (Set.ext fun y ↦ ?_)
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  constructor
  · rintro ⟨x', hA', hx'⟩
    have hx_eq : x' = x := funext fun i ↦ by simpa using hx' i
    have hcomp : Fin.append y x' ∘ swap = Fin.append x y := by
      ext u
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u
      · simp [swap, hx_eq]
      · simp [swap]
    rwa [hcomp] at hA'
  · intro hyA
    refine ⟨x, ?_, fun i ↦ by simp⟩
    have hcomp : Fin.append y x ∘ swap = Fin.append x y := by
      ext u
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u <;> simp [swap]
    rwa [hcomp]

/-- Preimage of an `anDiv`-definable set under a globally `anDiv`-definable map is definable. -/
lemma isDefinable_preimage_map_anDiv {k l : ℕ} {A : Set (Fin l → ℝ)}
    {g : (Fin k → ℝ) → (Fin l → ℝ)}
    (hA : Real.anDivOMinimalStructure.IsDefinable A)
    (hg : Real.anDivOMinimalStructure.IsDefinableMap Set.univ g) :
    Real.anDivOMinimalStructure.IsDefinable {w : Fin k → ℝ | g w ∈ A} := by
  let D := Real.anDivOMinimalStructure
  have hA2 : D.IsDefinable {z : Fin (k + l) → ℝ | z ∘ Fin.natAdd k ∈ A} :=
    hA.preimage_coord (Fin.natAdd k)
  have hEqs : D.IsDefinable (⋂ idx : Fin l,
      {z : Fin (k + l) → ℝ | z (Fin.natAdd k idx) = g (z ∘ Fin.castAdd l) idx}) := by
    refine isDefinable_iInter_anDiv _ fun idx ↦ ?_
    have hf : D.IsDefinableFun Set.univ (fun z : Fin (k + l) → ℝ ↦ g (z ∘ Fin.castAdd l) idx) :=
      (hg.2 idx).comp_map
        ⟨Real.OMinimalStructure.IsDefinable.univ D _,
          fun i ↦ Real.OMinimalStructure.IsDefinableFun.proj
            (Real.OMinimalStructure.IsDefinable.univ D _) (Fin.castAdd l i)⟩
        (fun _ _ ↦ trivial)
    have hproj := Real.OMinimalStructure.IsDefinableFun.proj
      (Real.OMinimalStructure.IsDefinable.univ D (k + l)) (Fin.natAdd k idx)
    refine ((hproj.sub hf).inter (Real.OMinimalStructure.IsDefinable.poly_zero D
      (MvPolynomial.X (Fin.last (k + l))))).exists_snoc.of_eq (Set.ext fun z ↦ ?_)
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Fin.init_snoc, Fin.snoc_last,
      MvPolynomial.eval_X]
    exact ⟨fun ⟨_, ⟨_, ht⟩, ht0⟩ ↦ by linarith, fun h ↦ ⟨0, ⟨trivial, by linarith⟩, rfl⟩⟩
  refine (hA2.inter hEqs).exists_append.of_eq (Set.ext fun w ↦ ?_)
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  constructor
  · rintro ⟨v, hvA, hveq⟩
    have hl : Fin.append w v ∘ Fin.castAdd l = w := funext (Fin.append_left w v)
    have hr : Fin.append w v ∘ Fin.natAdd k = v := funext (Fin.append_right w v)
    have hv : v = g w := funext fun idx ↦ by
      have hi := hveq idx
      change Fin.append w v (Fin.natAdd k idx) = g (Fin.append w v ∘ Fin.castAdd l) idx at hi
      rwa [Fin.append_right, hl] at hi
    change Fin.append w v ∘ Fin.natAdd k ∈ A at hvA
    rwa [hr, hv] at hvA
  · intro hw
    have hr : Fin.append w (g w) ∘ Fin.natAdd k = g w := funext (Fin.append_right w (g w))
    have hl : Fin.append w (g w) ∘ Fin.castAdd l = w := funext (Fin.append_left w (g w))
    refine ⟨g w, by rwa [hr], fun idx ↦ ?_⟩
    rw [Fin.append_right, hl]

/-- Every `evalRexpPoly hr P` is globally definable in `Real.anDivOMinimalStructure`. -/
lemma isDefinableFun_evalRexpPoly_anDiv {N r : ℕ} (hr : r ≤ N)
    (P : MvPolynomial (Fin N ⊕ Fin r) ℝ) :
    Real.anDivOMinimalStructure.IsDefinableFun Set.univ (evalRexpPoly hr P) := by
  rw [Real.OMinimalStructure.isDefinableFun_iff]
  have hterm : IsTermFun rexpFunctionFamily (fun z : Fin (N + 1) → ℝ ↦
      evalRexpPoly hr P (Fin.init z)) :=
    (isTermFun_evalRexpPoly hr P).comp_coord Fin.castSucc
  have hqf := IsQFDefinableIn.eqLocus (IsTermFun.proj (Fin.last N)) hterm
  exact (isDefinable_anDiv_of_isQFDefinableIn_rexp hqf).of_eq (by ext z; simp)

private lemma isDefinable_openUnitCube_anDiv (N : ℕ) :
    Real.anDivOMinimalStructure.IsDefinable (wOpenCube N) :=
  isDefinable_anDiv_of_isQFDefinableIn_rexp (isQFDefinableIn_openUnitCube rexpFunctionFamily N)

private lemma isDefinable_evalExpPoly_eq_zero_on_openCube {N : ℕ}
    (P : MvPolynomial (Fin N ⊕ Fin N) ℝ) :
    Real.anDivOMinimalStructure.IsDefinable
      {z : Fin N → ℝ | z ∈ wOpenCube N ∧ evalExpPoly le_rfl P z = 0} := by
  have hqf := (isQFDefinableIn_openUnitCube rexpFunctionFamily N).inter
    (IsQFDefinableIn.eqLocus (isTermFun_evalRexpPoly le_rfl P) IsTermFun.zero)
  refine (isDefinable_anDiv_of_isQFDefinableIn_rexp hqf).of_eq (Set.ext fun z ↦ ?_)
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun hz ↦ ?_
  rw [evalRexpPoly_eq_evalExpPoly le_rfl P fun j ↦
    mem_unitCube_iff.mp (wOpenCube_subset_unitCube N hz) j]

private lemma isDefinable_evalExpPoly_pos_on_openCube {N : ℕ}
    (P : MvPolynomial (Fin N ⊕ Fin N) ℝ) :
    Real.anDivOMinimalStructure.IsDefinable
      {z : Fin N → ℝ | z ∈ wOpenCube N ∧ 0 < evalExpPoly le_rfl P z} := by
  have hqf := (isQFDefinableIn_openUnitCube rexpFunctionFamily N).inter
    (IsQFDefinableIn.ltLocus IsTermFun.zero (isTermFun_evalRexpPoly le_rfl P))
  refine (isDefinable_anDiv_of_isQFDefinableIn_rexp hqf).of_eq (Set.ext fun z ↦ ?_)
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun hz ↦ ?_
  rw [evalRexpPoly_eq_evalExpPoly le_rfl P fun j ↦
    mem_unitCube_iff.mp (wOpenCube_subset_unitCube N hz) j]

/-- The locus of a `SmoothCurvePiece n m` is definable in `Real.anDivOMinimalStructure`. -/
lemma isDefinable_smoothCurvePiece_locus_anDiv {n m : ℕ} (Y : SmoothCurvePiece n m) :
    Real.anDivOMinimalStructure.IsDefinable Y.locus := by
  have h1 := isDefinable_openUnitCube_anDiv ((n + 1) + m)
  have h2 := isDefinable_iInter_anDiv _ fun i : Fin m ↦
    isDefinable_evalExpPoly_eq_zero_on_openCube (Y.H i)
  have h3 := (isDefinable_evalExpPoly_eq_zero_on_openCube (fiberJacDet Y.H)).compl
  have h4 := isDefinable_iInter_anDiv _ fun a : Fin Y.q ↦
    isDefinable_evalExpPoly_eq_zero_on_openCube (Y.F a)
  have h5 := isDefinable_iInter_anDiv _ fun b : Fin Y.r ↦
    isDefinable_evalExpPoly_pos_on_openCube (Y.G b)
  refine ((((h1.inter h2).inter h3).inter h4).inter h5).of_eq (Set.ext fun z ↦ ?_)
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq,
    SmoothCurvePiece.mem_locus_iff]
  exact ⟨fun ⟨⟨⟨⟨hc, hH⟩, hΔ⟩, hF⟩, hG⟩ ↦
      ⟨hc, fun i ↦ (hH i).2, fun h0 ↦ hΔ ⟨hc, h0⟩, fun a ↦ (hF a).2, fun b ↦ (hG b).2⟩,
    fun ⟨hc, hH, hΔ, hF, hG⟩ ↦
      ⟨⟨⟨⟨hc, fun i ↦ ⟨hc, hH i⟩⟩, fun h ↦ hΔ h.2⟩, fun a ↦ ⟨hc, hF a⟩⟩, fun b ↦ ⟨hc, hG b⟩⟩⟩

/-- The open-cube nonsingular `H`-locus of a `SmoothCurvePiece n m` is `anDiv`-definable. -/
lemma isDefinable_nsFiberOpen_anDiv {n m : ℕ} (Y : SmoothCurvePiece n m) :
    Real.anDivOMinimalStructure.IsDefinable
      {z : Fin ((n + 1) + m) → ℝ | z ∈ wOpenCube ((n + 1) + m) ∧
        (∀ i : Fin m, evalExpPoly le_rfl (Y.H i) z = 0) ∧
        evalExpPoly le_rfl (fiberJacDet Y.H) z ≠ 0} := by
  have h1 := isDefinable_openUnitCube_anDiv ((n + 1) + m)
  have h2 := isDefinable_iInter_anDiv _ fun i : Fin m ↦
    isDefinable_evalExpPoly_eq_zero_on_openCube (Y.H i)
  have h3 := (isDefinable_evalExpPoly_eq_zero_on_openCube (fiberJacDet Y.H)).compl
  refine ((h1.inter h2).inter h3).of_eq (Set.ext fun z ↦ ?_)
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨hc, hH⟩, hΔ⟩ ↦ ⟨hc, fun i ↦ (hH i).2, fun h0 ↦ hΔ ⟨hc, h0⟩⟩,
    fun ⟨hc, hH, hΔ⟩ ↦ ⟨⟨hc, fun i ↦ ⟨hc, hH i⟩⟩, fun h ↦ hΔ h.2⟩⟩

/-- Strict lexicographic order on `Fin m → ℝ`. -/
def IsLexLt {m : ℕ} (y y' : Fin m → ℝ) : Prop :=
  ∃ j : Fin m, (∀ i : Fin m, i < j → y i = y' i) ∧ y j < y' j

@[simp] lemma isLexLt_iff {m : ℕ} (y y' : Fin m → ℝ) :
    IsLexLt y y' ↔ ∃ j : Fin m, (∀ i : Fin m, i < j → y i = y' i) ∧ y j < y' j := Iff.rfl

private lemma isLexLt_irrefl {m : ℕ} (y : Fin m → ℝ) : ¬ IsLexLt y y := by
  rintro ⟨j, _, hlt⟩; exact lt_irrefl _ hlt

private lemma isLexLt_trans {m : ℕ} {a b c : Fin m → ℝ}
    (hab : IsLexLt a b) (hbc : IsLexLt b c) : IsLexLt a c := by
  rcases hab with ⟨j₁, heq₁, hlt₁⟩
  rcases hbc with ⟨j₂, heq₂, hlt₂⟩
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · refine ⟨j₁, fun i hi ↦ (heq₁ i hi).trans (heq₂ i (hi.trans hlt)), ?_⟩
    rwa [← heq₂ j₁ hlt]
  · exact ⟨j₁, fun i hi ↦ (heq₁ i hi).trans (heq₂ i hi), hlt₁.trans hlt₂⟩
  · refine ⟨j₂, fun i hi ↦ (heq₁ i (hi.trans hgt)).trans (heq₂ i hi), ?_⟩
    rwa [heq₁ j₂ hgt]

private lemma isLexLt_trichotomous {m : ℕ} (a b : Fin m → ℝ) :
    IsLexLt a b ∨ a = b ∨ IsLexLt b a := by
  classical
  by_cases heq : a = b
  · exact Or.inr (Or.inl heq)
  · have hex : ∃ j : ℕ, ∃ hj : j < m, a ⟨j, hj⟩ ≠ b ⟨j, hj⟩ := by
      by_contra hall
      push Not at hall
      exact heq (funext fun j ↦ hall j.val j.isLt)
    let j₀ := Nat.find hex
    obtain ⟨hj₀, hne⟩ := Nat.find_spec hex
    have hprev : ∀ i : Fin m, i < ⟨j₀, hj₀⟩ → a i = b i := fun i hi ↦ by
      by_contra hnei; exact Nat.find_min hex hi ⟨i.isLt, hnei⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨⟨j₀, hj₀⟩, hprev, hlt⟩
    · exact Or.inr (Or.inr ⟨⟨j₀, hj₀⟩, fun i hi ↦ (hprev i hi).symm, hgt⟩)

private lemma exists_unique_isLexMin_of_finite_nonempty {m : ℕ} {T : Set (Fin m → ℝ)}
    (hfin : T.Finite) (hne : T.Nonempty) :
    ∃! y : Fin m → ℝ, y ∈ T ∧ ∀ y' ∈ T, ¬ IsLexLt y' y := by
  classical
  have hex : ∀ s : Finset (Fin m → ℝ), s.Nonempty →
      ∃ y ∈ s, ∀ y' ∈ s, ¬ IsLexLt y' y := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro h; exact (Finset.not_nonempty_empty h).elim
    | insert a t _ ih =>
      intro _
      by_cases ht : t.Nonempty
      · obtain ⟨b, hbt, hbmin⟩ := ih ht
        rcases isLexLt_trichotomous a b with hab | rfl | hba
        · refine ⟨a, Finset.mem_insert_self a t, fun y' hy' hlt ↦ ?_⟩
          rcases Finset.mem_insert.mp hy' with rfl | hy't
          · exact isLexLt_irrefl _ hlt
          · exact hbmin y' hy't (isLexLt_trans hlt hab)
        · exact ⟨a, Finset.mem_insert_self a t, fun y' hy' hlt ↦ by
            rcases Finset.mem_insert.mp hy' with rfl | hy't
            · exact isLexLt_irrefl _ hlt
            · exact hbmin y' hy't hlt⟩
        · refine ⟨b, Finset.mem_insert_of_mem hbt, fun y' hy' hlt ↦ ?_⟩
          rcases Finset.mem_insert.mp hy' with rfl | hy't
          · exact isLexLt_irrefl _ (isLexLt_trans hlt hba)
          · exact hbmin y' hy't hlt
      · rw [Finset.not_nonempty_iff_eq_empty] at ht
        subst ht
        refine ⟨a, Finset.mem_singleton_self a, fun y' hy' hlt ↦ ?_⟩
        rw [Finset.mem_singleton.mp hy'] at hlt
        exact isLexLt_irrefl _ hlt
  have hne' : hfin.toFinset.Nonempty := by
    obtain ⟨y, hy⟩ := hne; exact ⟨y, hfin.mem_toFinset.mpr hy⟩
  obtain ⟨y, hy, hymin⟩ := hex hfin.toFinset hne'
  refine ⟨y, ⟨hfin.mem_toFinset.mp hy, fun y' hy' ↦ hymin y' (hfin.mem_toFinset.mpr hy')⟩, ?_⟩
  rintro y' ⟨hy'T, hy'min⟩
  rcases isLexLt_trichotomous y' y with hlt | heq | hgt
  · exact (hymin y' (hfin.mem_toFinset.mpr hy'T) hlt).elim
  · exact heq
  · exact (hy'min y (hfin.mem_toFinset.mp hy) hgt).elim

/-- The graph of the lexicographic minimum selector on fibers of `S ⊆ Fin (k + m) → ℝ`. -/
def GraphLexMin {k m : ℕ} (S : Set (Fin (k + m) → ℝ)) : Set (Fin (k + m) → ℝ) :=
  {w | w ∈ S ∧ ∀ y' : Fin m → ℝ,
    Fin.append (w ∘ Fin.castAdd m) y' ∈ S → ¬ IsLexLt y' (w ∘ Fin.natAdd k)}

@[simp] lemma mem_graphLexMin_iff {k m : ℕ} (S : Set (Fin (k + m) → ℝ))
    (w : Fin (k + m) → ℝ) :
    w ∈ GraphLexMin S ↔ w ∈ S ∧ ∀ y' : Fin m → ℝ,
      Fin.append (w ∘ Fin.castAdd m) y' ∈ S → ¬ IsLexLt y' (w ∘ Fin.natAdd k) := Iff.rfl

lemma isDefinable_graphLexMin_anDiv {k m : ℕ} {S : Set (Fin (k + m) → ℝ)}
    (hS : Real.anDivOMinimalStructure.IsDefinable S) :
    Real.anDivOMinimalStructure.IsDefinable (GraphLexMin S) := by
  let D := Real.anDivOMinimalStructure
  let perm' : Fin (k + m) → Fin ((k + m) + m) :=
    Fin.addCases (fun i ↦ Fin.castAdd m (Fin.castAdd m i)) (fun j ↦ Fin.natAdd (k + m) j)
  have hS' : D.IsDefinable {z : Fin ((k + m) + m) → ℝ | z ∘ perm' ∈ S} :=
    hS.preimage_coord perm'
  have hLex : D.IsDefinable {z : Fin ((k + m) + m) → ℝ |
      IsLexLt (z ∘ Fin.natAdd (k + m)) (fun j : Fin m ↦ z (Fin.castAdd m (Fin.natAdd k j)))} := by
    have hpiece : ∀ j : Fin m, D.IsDefinable {z : Fin ((k + m) + m) → ℝ |
        (∀ i : Fin m, i < j → z (Fin.natAdd (k + m) i) = z (Fin.castAdd m (Fin.natAdd k i))) ∧
        z (Fin.natAdd (k + m) j) < z (Fin.castAdd m (Fin.natAdd k j))} := fun j ↦ by
      have heqs : D.IsDefinable (⋂ i : Fin m, if i < j then
          {z : Fin ((k + m) + m) → ℝ |
            z (Fin.natAdd (k + m) i) = z (Fin.castAdd m (Fin.natAdd k i))} else Set.univ) :=
        isDefinable_iInter_anDiv _ fun i ↦ by
          by_cases hij : i < j
          · simp only [hij, ↓reduceIte]
            exact Real.OMinimalStructure.IsDefinable.eq_coord D _ _
          · simp only [hij, ↓reduceIte]
            exact Real.OMinimalStructure.IsDefinable.univ D _
      have hlt := Real.OMinimalStructure.IsDefinable.lt_coord D
        (Fin.natAdd (k + m) j) (Fin.castAdd m (Fin.natAdd k j))
      refine (heqs.inter hlt).of_eq (Set.ext fun z ↦ ?_)
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      refine and_congr_left fun _ ↦ ⟨fun h i hij ↦ ?_, fun h i ↦ ?_⟩
      · have hi := h i; simp only [hij, ↓reduceIte] at hi; exact hi
      · by_cases hij : i < j
        · simp only [hij, ↓reduceIte]; exact h i hij
        · simp only [hij, ↓reduceIte]; trivial
    exact (isDefinable_iUnion_anDiv _ hpiece).of_eq (by ext z; simp)
  have hBad : D.IsDefinable {w : Fin (k + m) → ℝ | ∃ y' : Fin m → ℝ,
      Fin.append (w ∘ Fin.castAdd m) y' ∈ S ∧ IsLexLt y' (w ∘ Fin.natAdd k)} := by
    refine (hS'.inter hLex).exists_append.of_eq (Set.ext fun w ↦ ?_)
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    refine exists_congr fun y' ↦ ?_
    have hp : Fin.append w y' ∘ perm' = Fin.append (w ∘ Fin.castAdd m) y' := by
      ext u; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u <;> simp [perm']
    have hl1 : Fin.append w y' ∘ Fin.natAdd (k + m) = y' := funext (Fin.append_right w y')
    have hl2 : (fun j : Fin m ↦ Fin.append w y' (Fin.castAdd m (Fin.natAdd k j))) =
        w ∘ Fin.natAdd k := funext fun j ↦ by simp
    rw [hp, hl1, hl2]
  exact (hS.sdiff hBad).of_eq (by ext w; simp [GraphLexMin])

/-- Lexicographic minimum selector on the fibers of `S ⊆ Fin (k + m) → ℝ`. -/
noncomputable def lexMin {k m : ℕ} (S : Set (Fin (k + m) → ℝ))
    (x : Fin k → ℝ) : Fin m → ℝ := by
  classical
  exact if h : ∃ y : Fin m → ℝ, Fin.append x y ∈ GraphLexMin S then Classical.choose h else 0

lemma lexMin_spec_of_finite {k m : ℕ} {S : Set (Fin (k + m) → ℝ)} {x : Fin k → ℝ}
    (hfin : ({y : Fin m → ℝ | Fin.append x y ∈ S}).Finite)
    (hne : ({y : Fin m → ℝ | Fin.append x y ∈ S}).Nonempty) :
    Fin.append x (lexMin S x) ∈ GraphLexMin S := by
  obtain ⟨y, hy, _⟩ := exists_unique_isLexMin_of_finite_nonempty hfin hne
  have hex : ∃ y₀ : Fin m → ℝ, Fin.append x y₀ ∈ GraphLexMin S := by
    refine ⟨y, hy.1, fun y' hy' ↦ ?_⟩
    have hl : Fin.append x y ∘ Fin.castAdd m = x := funext (Fin.append_left x y)
    have hr : Fin.append x y ∘ Fin.natAdd k = y := funext (Fin.append_right x y)
    rw [hl] at hy'
    rw [hr]
    exact hy.2 y' hy'
  dsimp only [lexMin]
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

lemma graphLexMin_eq_lexMin_of_finite {k m : ℕ} {S : Set (Fin (k + m) → ℝ)}
    {x : Fin k → ℝ} (hfin : ({y : Fin m → ℝ | Fin.append x y ∈ S}).Finite)
    {y : Fin m → ℝ} :
    Fin.append x y ∈ GraphLexMin S ↔
      (∃ y₀ : Fin m → ℝ, Fin.append x y₀ ∈ S) ∧ y = lexMin S x := by
  constructor
  · intro hy
    have hne : ({y₀ : Fin m → ℝ | Fin.append x y₀ ∈ S}).Nonempty := ⟨y, hy.1⟩
    refine ⟨hne, ?_⟩
    have hmin := lexMin_spec_of_finite hfin hne
    obtain ⟨yStar, _, huniq⟩ := exists_unique_isLexMin_of_finite_nonempty hfin hne
    have h1 : y = yStar := huniq y ⟨hy.1, fun y' hy' ↦ by
      have h := hy.2 y'
      have hl : Fin.append x y ∘ Fin.castAdd m = x := funext (Fin.append_left x y)
      have hr : Fin.append x y ∘ Fin.natAdd k = y := funext (Fin.append_right x y)
      rw [hl, hr] at h; exact h hy'⟩
    have h2 : lexMin S x = yStar := huniq (lexMin S x) ⟨hmin.1, fun y' hy' ↦ by
      have h := hmin.2 y'
      have hl : Fin.append x (lexMin S x) ∘ Fin.castAdd m = x :=
        funext (Fin.append_left x (lexMin S x))
      have hr : Fin.append x (lexMin S x) ∘ Fin.natAdd k = lexMin S x :=
        funext (Fin.append_right x (lexMin S x))
      rw [hl, hr] at h; exact h hy'⟩
    exact h1.trans h2.symm
  · rintro ⟨hne, rfl⟩
    exact lexMin_spec_of_finite hfin hne

/-- The lexicographic minimum selector `lexMin S` is an `anDiv`-definable map whenever `S` is
definable with finite fibers. -/
lemma isDefinableMap_lexMin_anDiv {k m : ℕ} {S : Set (Fin (k + m) → ℝ)}
    (hS : Real.anDivOMinimalStructure.IsDefinable S)
    (hfin : ∀ x : Fin k → ℝ, ({y : Fin m → ℝ | Fin.append x y ∈ S}).Finite) :
    Real.anDivOMinimalStructure.IsDefinableMap
      {x : Fin k → ℝ | ∃ y : Fin m → ℝ, Fin.append x y ∈ S} (lexMin S) := by
  let D := Real.anDivOMinimalStructure
  have hU : D.IsDefinable {x : Fin k → ℝ | ∃ y : Fin m → ℝ, Fin.append x y ∈ S} :=
    hS.exists_append
  have hG : D.IsDefinable (GraphLexMin S) := isDefinable_graphLexMin_anDiv hS
  refine ⟨hU, fun j ↦ ?_⟩
  rw [Real.OMinimalStructure.isDefinableFun_iff]
  let perm1 : Fin (k + m) → Fin ((k + 1) + m) :=
    Fin.addCases (fun i ↦ Fin.castAdd m i.castSucc) (fun l ↦ Fin.natAdd (k + 1) l)
  have hG' : D.IsDefinable {z : Fin ((k + 1) + m) → ℝ | z ∘ perm1 ∈ GraphLexMin S} :=
    hG.preimage_coord perm1
  have heq := Real.OMinimalStructure.IsDefinable.eq_coord D
    (Fin.castAdd m (Fin.last k)) (Fin.natAdd (k + 1) j)
  refine (hG'.inter heq).exists_append.of_eq (Set.ext fun w ↦ ?_)
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨y, hyG, hyj⟩
    have hp : Fin.append w y ∘ perm1 = Fin.append (Fin.init w) y := by
      ext u; refine Fin.addCases (fun i ↦ ?_) (fun l ↦ ?_) u <;> simp [perm1, Fin.init]
    rw [hp] at hyG
    obtain ⟨hne, hy_eq⟩ := (graphLexMin_eq_lexMin_of_finite (hfin (Fin.init w))).mp hyG
    refine ⟨hne, ?_⟩
    simpa [hy_eq] using hyj
  · rintro ⟨hne, hwj⟩
    refine ⟨lexMin S (Fin.init w), ?_, ?_⟩
    · have hp : Fin.append w (lexMin S (Fin.init w)) ∘ perm1 =
          Fin.append (Fin.init w) (lexMin S (Fin.init w)) := by
        ext u; refine Fin.addCases (fun i ↦ ?_) (fun l ↦ ?_) u <;> simp [perm1, Fin.init]
      rw [hp]
      exact lexMin_spec_of_finite (hfin (Fin.init w)) hne
    · simpa using hwj

/-! ### Section 3: Piecewise Continuous Graphs and Finiteness of `SmoothCurvePiece.badSlice` -/

private lemma append_one_zero {m : ℕ} (u : Fin 1 → ℝ) (y : Fin m → ℝ) :
    Fin.append u y (0 : Fin (1 + m)) = u 0 := by
  change Fin.append u y (Fin.castAdd m (0 : Fin 1)) = u 0
  exact Fin.append_left u y 0

private lemma exists_Ioo_continuousOn_of_isDefinableFun_anDiv {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ}
    (hf : Real.anDivOMinimalStructure.IsDefinableFun
      {u : Fin 1 → ℝ | u 0 ∈ Set.Ioo a b} (fun u ↦ f (u 0))) :
    ∃ a' b' : ℝ, a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧ ContinuousOn f (Set.Ioo a' b') := by
  let D := Real.anDivOMinimalStructure
  have hf1 : D.lang.IsDefinable₁On Set.univ f (Set.Ioo a b) :=
    ⟨Real.OMinimalStructure.definable_lang_iff.mpr hf.definable_domain,
     Real.OMinimalStructure.definable_lang_iff.mpr (hf.of_eq (Set.ext fun z ↦ by
       simp only [Set.mem_ofPred_eq, Set.mem_graphOn, Fin.init, Fin.castSucc_zero, Fin.last]
       tauto))⟩
  obtain ⟨k, c, hc_mono, hc0, hclast, _, hcells⟩ :=
    FirstOrder.Language.exists_strictMono_partition_Ioo_of_isDefinable₁On hab hf1
  refine ⟨c 0, c (Fin.succ 0), hc0.ge,
    by simpa only [Fin.castSucc_zero] using hc_mono (Fin.castSucc_lt_succ (i := 0)),
    hclast ▸ hc_mono.monotone (Fin.le_last _), ?_⟩
  simpa only [Fin.castSucc_zero] using (hcells 0).1

private lemma exists_Ioo_continuousOn_of_isDefinableMap_anDiv {m : ℕ} {a b : ℝ} (hab : a < b)
    {f : ℝ → Fin m → ℝ}
    (hf : Real.anDivOMinimalStructure.IsDefinableMap
      {u : Fin 1 → ℝ | u 0 ∈ Set.Ioo a b} (fun u ↦ f (u 0))) :
    ∃ a' b' : ℝ, a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧ ContinuousOn f (Set.Ioo a' b') := by
  induction m with
  | zero =>
    exact ⟨a, b, le_rfl, hab, le_rfl, continuousOn_pi.mpr fun j ↦ Fin.elim0 j⟩
  | succ m ih =>
    have hf_init : Real.anDivOMinimalStructure.IsDefinableMap
        {u : Fin 1 → ℝ | u 0 ∈ Set.Ioo a b} (fun u ↦ (fun s ↦ Fin.init (f s)) (u 0)) :=
      ⟨hf.1, fun j ↦ hf.2 j.castSucc⟩
    obtain ⟨a₁, b₁, ha₁, hab₁, hb₁, hcont₁⟩ := ih (f := fun s ↦ Fin.init (f s)) hf_init
    have hIoo_def : Real.anDivOMinimalStructure.IsDefinable
        {u : Fin 1 → ℝ | u 0 ∈ Set.Ioo a₁ b₁} :=
      (Real.OMinimalStructure.IsDefinable.const_lt_coord Real.anDivOMinimalStructure a₁ 0).inter
        (Real.OMinimalStructure.IsDefinable.coord_lt_const Real.anDivOMinimalStructure 0 b₁)
    have hf_last : Real.anDivOMinimalStructure.IsDefinableFun
        {u : Fin 1 → ℝ | u 0 ∈ Set.Ioo a₁ b₁} (fun u ↦ f (u 0) (Fin.last m)) :=
      (hf.2 (Fin.last m)).mono hIoo_def fun _ hu ↦ ⟨ha₁.trans_lt hu.1, hu.2.trans_le hb₁⟩
    obtain ⟨a₂, b₂, ha₂, hab₂, hb₂, hcont₂⟩ :=
      exists_Ioo_continuousOn_of_isDefinableFun_anDiv
        (f := fun s ↦ f s (Fin.last m)) hab₁ hf_last
    refine ⟨a₂, b₂, ha₁.trans ha₂, hab₂, hb₂.trans hb₁, continuousOn_pi.mpr fun j ↦ ?_⟩
    refine Fin.lastCases hcont₂ (fun i ↦ ?_) j
    exact ((continuousOn_pi.mp hcont₁) i).mono fun _ hs ↦ ⟨ha₂.trans_lt hs.1, hs.2.trans_le hb₂⟩

private lemma exists_Ioo_eq_iUnion_continuous_graphs {m : ℕ} :
    ∀ (K : ℕ) (S : Set (Fin (1 + m) → ℝ)) (a b : ℝ), a < b →
      Real.anDivOMinimalStructure.IsDefinable S →
      (∀ s ∈ Set.Ioo a b, ({y : Fin m → ℝ | Fin.append ![s] y ∈ S}).Finite ∧
        ({y : Fin m → ℝ | Fin.append ![s] y ∈ S}).ncard ≤ K) →
      ∃ (a' b' : ℝ) (r : ℕ) (f : Fin r → ℝ → Fin m → ℝ),
        a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧
        (∀ i : Fin r, ContinuousOn (f i) (Set.Ioo a' b')) ∧
        (∀ s ∈ Set.Ioo a' b', ∀ y : Fin m → ℝ,
          Fin.append ![s] y ∈ S ↔ ∃ i : Fin r, y = f i s) := by
  intro K
  induction K with
  | zero =>
    intro S a b hab _ hfib
    refine ⟨a, b, 0, Fin.elim0, le_rfl, hab, le_rfl, fun i ↦ Fin.elim0 i, fun s hs y ↦ ?_⟩
    have h0 : ({y' : Fin m → ℝ | Fin.append ![s] y' ∈ S}).ncard = 0 :=
      Nat.eq_zero_of_le_zero (hfib s hs).2
    have hemp : {y' : Fin m → ℝ | Fin.append ![s] y' ∈ S} = ∅ :=
      (Set.ncard_eq_zero (hfib s hs).1).mp h0
    constructor
    · intro hy; have : y ∈ (∅ : Set (Fin m → ℝ)) := hemp ▸ hy; exact this.elim
    · rintro ⟨i, _⟩; exact Fin.elim0 i
  | succ K ih =>
    intro S a b hab hS hfib
    let D := Real.anDivOMinimalStructure
    let U : Set (Fin 1 → ℝ) := {u | u 0 ∈ Set.Ioo a b ∧ ∃ y : Fin m → ℝ, Fin.append u y ∈ S}
    have hIoo_def : D.IsDefinable {u : Fin 1 → ℝ | u 0 ∈ Set.Ioo a b} :=
      (Real.OMinimalStructure.IsDefinable.const_lt_coord D a 0).inter
        (Real.OMinimalStructure.IsDefinable.coord_lt_const D 0 b)
    have hU_def : D.IsDefinable U := hIoo_def.inter hS.exists_append
    let U1 : Set ℝ := {s : ℝ | ![s] ∈ U}
    have hU1_fupi : U1.IsFiniteUnionOfPointsAndIntervals :=
      hU_def.isFiniteUnionOfPointsAndIntervals_fin_one
    by_cases hinf : U1.Infinite
    · obtain ⟨a₁, b₁, hab₁, hsub₁⟩ := hU1_fupi.infinite_iff_exists_Ioo_subset.mp hinf
      have hIoo_sub : Set.Ioo a₁ b₁ ⊆ Set.Ioo a b := fun s hs ↦ (hsub₁ hs).1
      have ha₁ : a ≤ a₁ := ((Set.Ioo_subset_Ioo_iff hab₁).mp hIoo_sub).1
      have hb₁ : b₁ ≤ b := ((Set.Ioo_subset_Ioo_iff hab₁).mp hIoo_sub).2
      let S_loc : Set (Fin (1 + m) → ℝ) := {w | w 0 ∈ Set.Ioo a₁ b₁} ∩ S
      have hIoo₁_def : D.IsDefinable {u : Fin 1 → ℝ | u 0 ∈ Set.Ioo a₁ b₁} :=
        (Real.OMinimalStructure.IsDefinable.const_lt_coord D a₁ 0).inter
          (Real.OMinimalStructure.IsDefinable.coord_lt_const D 0 b₁)
      have hSloc_def : D.IsDefinable S_loc :=
        (hIoo₁_def.preimage_coord (Fin.castAdd m)).inter hS
      have hSloc_fin : ∀ u : Fin 1 → ℝ, ({y : Fin m → ℝ | Fin.append u y ∈ S_loc}).Finite := by
        intro u
        by_cases hu : u 0 ∈ Set.Ioo a₁ b₁
        · have heq : u = ![u 0] := by ext i; fin_cases i; rfl
          refine (hfib (u 0) (hIoo_sub hu)).1.subset fun y hy ↦ ?_
          have hy2 : Fin.append u y ∈ S := hy.2
          rw [heq] at hy2
          exact hy2
        · refine Set.finite_empty.subset fun y hy ↦ ?_
          have hy1 : Fin.append u y 0 ∈ Set.Ioo a₁ b₁ := hy.1
          rw [append_one_zero] at hy1
          exact (hu hy1).elim
      have hmap_lex := isDefinableMap_lexMin_anDiv hSloc_def hSloc_fin
      have hdom_eq : {u : Fin 1 → ℝ | ∃ y : Fin m → ℝ, Fin.append u y ∈ S_loc} =
          {u : Fin 1 → ℝ | u 0 ∈ Set.Ioo a₁ b₁} := by
        ext u
        have heq : u = ![u 0] := by ext i; fin_cases i; rfl
        simp only [Set.mem_ofPred_eq, S_loc, Set.mem_inter_iff]
        refine ⟨fun ⟨y, hu, _⟩ ↦ by rwa [append_one_zero] at hu, fun hu ↦ ?_⟩
        obtain ⟨_, y, hy⟩ := hsub₁ hu
        exact ⟨y, by rwa [append_one_zero], by rwa [heq]⟩
      let g : ℝ → Fin m → ℝ := fun s ↦ lexMin S_loc ![s]
      have hg_map : D.IsDefinableMap {u : Fin 1 → ℝ | u 0 ∈ Set.Ioo a₁ b₁} (fun u ↦ g (u 0)) := by
        rw [hdom_eq] at hmap_lex
        refine ⟨hmap_lex.1, fun j ↦ (hmap_lex.2 j).congr fun u _ ↦ ?_⟩
        have heq : u = ![u 0] := by ext i; fin_cases i; rfl
        dsimp only [g]
        rw [← heq]
      obtain ⟨a₂, b₂, ha₂, hab₂, hb₂, hg_cont⟩ :=
        exists_Ioo_continuousOn_of_isDefinableMap_anDiv hab₁ hg_map
      let S' : Set (Fin (1 + m) → ℝ) := S_loc \ GraphLexMin S_loc
      have hS'_def : D.IsDefinable S' := hSloc_def.sdiff (isDefinable_graphLexMin_anDiv hSloc_def)
      have hS'_fib : ∀ s ∈ Set.Ioo a₂ b₂,
          ({y : Fin m → ℝ | Fin.append ![s] y ∈ S'}).Finite ∧
          ({y : Fin m → ℝ | Fin.append ![s] y ∈ S'}).ncard ≤ K := by
        intro s hs
        have hs1 : s ∈ Set.Ioo a₁ b₁ := ⟨ha₂.trans_lt hs.1, hs.2.trans_le hb₂⟩
        have hsab : s ∈ Set.Ioo a b := hIoo_sub hs1
        have hfib_eq : {y : Fin m → ℝ | Fin.append ![s] y ∈ S_loc} =
            {y : Fin m → ℝ | Fin.append ![s] y ∈ S} := by
          ext y
          simp only [Set.mem_ofPred_eq, S_loc, Set.mem_inter_iff, append_one_zero,
            Matrix.cons_val_zero, hs1, true_and]
        have hgs_mem : g s ∈ {y : Fin m → ℝ | Fin.append ![s] y ∈ S} := by
          have hne : ({y : Fin m → ℝ | Fin.append ![s] y ∈ S_loc}).Nonempty := by
            rw [hfib_eq]; exact (hsub₁ hs1).2
          exact (lexMin_spec_of_finite (hSloc_fin ![s]) hne).1.2
        have hS'_eq : {y : Fin m → ℝ | Fin.append ![s] y ∈ S'} =
            {y : Fin m → ℝ | Fin.append ![s] y ∈ S} \ {g s} := by
          ext y
          simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff, S']
          rw [graphLexMin_eq_lexMin_of_finite (hSloc_fin ![s])]
          simp only [S_loc, Set.mem_inter_iff, Set.mem_ofPred_eq, append_one_zero,
            Matrix.cons_val_zero, hs1, true_and, g]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h2 ⟨(hsub₁ hs1).2, h⟩⟩,
            fun ⟨h1, h2⟩ ↦ ⟨h1, fun ⟨_, h⟩ ↦ h2 h⟩⟩
        rw [hS'_eq]
        refine ⟨(hfib s hsab).1.sdiff, ?_⟩
        have hcard := Set.ncard_sdiff_singleton_of_mem hgs_mem
        have hle := (hfib s hsab).2
        omega
      obtain ⟨a', b', r', f', ha', hab', hb', hf'_cont, hf'_iff⟩ := ih S' a₂ b₂ hab₂ hS'_def hS'_fib
      refine ⟨a', b', r' + 1, Fin.snoc f' g, (ha₁.trans ha₂).trans ha', hab',
        (hb'.trans hb₂).trans hb₁, fun i ↦ ?_, fun s hs y ↦ ?_⟩
      · refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa only [Fin.snoc_last] using
            hg_cont.mono fun _ (ht : _ ∈ Set.Ioo a' b') ↦ ⟨ha'.trans_lt ht.1, ht.2.trans_le hb'⟩
        · simpa only [Fin.snoc_castSucc] using hf'_cont j
      · have hs2 : s ∈ Set.Ioo a₂ b₂ := ⟨ha'.trans_lt hs.1, hs.2.trans_le hb'⟩
        have hs1 : s ∈ Set.Ioo a₁ b₁ := ⟨ha₂.trans_lt hs2.1, hs2.2.trans_le hb₂⟩
        have hgs_in : Fin.append ![s] (g s) ∈ S := by
          have hne : ({y₀ : Fin m → ℝ | Fin.append ![s] y₀ ∈ S_loc}).Nonempty := by
            obtain ⟨_, y₀, hy₀⟩ := hsub₁ hs1
            refine ⟨y₀, ?_, hy₀⟩
            change Fin.append ![s] y₀ 0 ∈ Set.Ioo a₁ b₁
            rw [append_one_zero]
            exact hs1
          exact (lexMin_spec_of_finite (hSloc_fin ![s]) hne).1.2
        constructor
        · intro hyS
          by_cases hyg : y = g s
          · exact ⟨Fin.last r', by simpa using hyg⟩
          · have hyS' : Fin.append ![s] y ∈ S' := by
              refine ⟨⟨?_, hyS⟩, fun hmin ↦ ?_⟩
              · change Fin.append ![s] y 0 ∈ Set.Ioo a₁ b₁
                rw [append_one_zero]
                exact hs1
              · exact hyg ((graphLexMin_eq_lexMin_of_finite (hSloc_fin ![s])).mp hmin).2
            obtain ⟨j, hj⟩ := (hf'_iff s hs y).mp hyS'
            exact ⟨j.castSucc, by simpa using hj⟩
        · rintro ⟨i, rfl⟩
          refine Fin.lastCases (by simpa using hgs_in) (fun j ↦ ?_) i
          have hmem' : Fin.append ![s] (f' j s) ∈ S' := (hf'_iff s hs (f' j s)).mpr ⟨j, rfl⟩
          simpa using hmem'.1.2
    · rw [Set.not_infinite] at hinf
      classical
      by_cases hne : U1.Nonempty
      · have hne' : hinf.toFinset.Nonempty := by
          obtain ⟨s, hs⟩ := hne; exact ⟨s, hinf.mem_toFinset.mpr hs⟩
        let M := hinf.toFinset.max' hne'
        have hM_mem : M ∈ U1 := hinf.mem_toFinset.mp (Finset.max'_mem _ hne')
        refine ⟨M, b, 0, Fin.elim0, hM_mem.1.1.le, hM_mem.1.2, le_rfl,
          fun i ↦ Fin.elim0 i, fun s hs y ↦ ?_⟩
        constructor
        · intro hyS
          have hsU : s ∈ U1 := ⟨⟨hM_mem.1.1.trans hs.1, hs.2⟩, y, hyS⟩
          have hle : s ≤ M := Finset.le_max' _ s (hinf.mem_toFinset.mpr hsU)
          linarith [hs.1]
        · rintro ⟨i, _⟩; exact Fin.elim0 i
      · refine ⟨a, b, 0, Fin.elim0, le_rfl, hab, le_rfl, fun i ↦ Fin.elim0 i, fun s hs y ↦ ?_⟩
        constructor
        · intro hyS; exact (hne ⟨s, hs, y, hyS⟩).elim
        · rintro ⟨i, _⟩; exact Fin.elim0 i

private lemma isDefinable_sliceVec_anDiv {n m : ℕ} (Y : SmoothCurvePiece n m) (x : Fin n → ℝ) :
    Real.anDivOMinimalStructure.IsDefinable {v : Fin (1 + m) → ℝ |
      Fin.append (Fin.snoc x (v 0)) (fun j ↦ v (Fin.natAdd 1 j)) ∈ Y.locus} := by
  let eAssoc : Fin ((n + 1) + m) → Fin (n + (1 + m)) :=
    Fin.addCases
      (Fin.lastCases (Fin.natAdd n (0 : Fin (1 + m))) (fun i ↦ Fin.castAdd (1 + m) i))
      (fun j ↦ Fin.natAdd n (Fin.natAdd 1 j))
  refine (isDefinable_fixLeft_anDiv
    ((isDefinable_smoothCurvePiece_locus_anDiv Y).preimage_coord eAssoc) x).of_eq
    (Set.ext fun v ↦ ?_)
  simp only [Set.mem_ofPred_eq]
  refine iff_of_eq (congrArg (· ∈ Y.locus) (funext fun idx ↦ ?_))
  refine Fin.addCases (fun a ↦ ?_) (fun j ↦ ?_) idx
  · refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> simp [eAssoc]
  · simp [eAssoc]

private lemma isDefinable_badSlice_anDiv {n m : ℕ} (Y : SmoothCurvePiece n m) (x : Fin n → ℝ) :
    Real.anDivOMinimalStructure.IsDefinable {u : Fin 1 → ℝ | u 0 ∈ Y.badSlice x} := by
  let D := Real.anDivOMinimalStructure
  let Sx : Set (Fin (1 + m) → ℝ) :=
    {v | Fin.append (Fin.snoc x (v 0)) (fun j ↦ v (Fin.natAdd 1 j)) ∈ Y.locus}
  have hSx_def : D.IsDefinable Sx := isDefinable_sliceVec_anDiv Y x
  let ClSx : Set (Fin (1 + m) → ℝ) :=
    {v | ∀ ε : ℝ, 0 < ε → ∃ v' : Fin (1 + m) → ℝ,
      (∀ k : Fin (1 + m), |v' k - v k| < ε) ∧ v' ∈ Sx}
  have hClSx_def : D.IsDefinable ClSx := by
    let N := ((1 + m) + 1) + (1 + m)
    have hClose : D.IsDefinable {z : Fin N → ℝ |
        ∀ k : Fin (1 + m), |z (Fin.natAdd ((1 + m) + 1) k) -
          z (Fin.castAdd (1 + m) k.castSucc)| <
          z (Fin.castAdd (1 + m) (Fin.last (1 + m)))} := by
      have hk : ∀ k : Fin (1 + m), D.IsDefinable {z : Fin N → ℝ |
          |z (Fin.natAdd ((1 + m) + 1) k) - z (Fin.castAdd (1 + m) k.castSucc)| <
            z (Fin.castAdd (1 + m) (Fin.last (1 + m)))} := fun k ↦ by
        let P1 : MvPolynomial (Fin N) ℝ :=
          MvPolynomial.X (Fin.natAdd ((1 + m) + 1) k) -
          MvPolynomial.X (Fin.castAdd (1 + m) k.castSucc)
        let P2 : MvPolynomial (Fin N) ℝ :=
          MvPolynomial.X (Fin.castAdd (1 + m) (Fin.last (1 + m)))
        have hhi : D.IsDefinable {z : Fin N → ℝ |
            z (Fin.natAdd ((1 + m) + 1) k) - z (Fin.castAdd (1 + m) k.castSucc) <
              z (Fin.castAdd (1 + m) (Fin.last (1 + m)))} :=
          (Real.OMinimalStructure.IsDefinable.poly_le D P2 P1).compl.of_eq (by
            ext z; simp [P1, P2])
        have hlo : D.IsDefinable {z : Fin N → ℝ |
            -z (Fin.castAdd (1 + m) (Fin.last (1 + m))) <
              z (Fin.natAdd ((1 + m) + 1) k) - z (Fin.castAdd (1 + m) k.castSucc)} :=
          (Real.OMinimalStructure.IsDefinable.poly_le D P1 (-P2)).compl.of_eq (by
            ext z; simp [P1, P2])
        exact (hlo.inter hhi).of_eq (by ext z; simp [abs_lt])
      exact (isDefinable_iInter_anDiv _ hk).of_eq (by ext z; simp)
    have hSx' : D.IsDefinable {z : Fin N → ℝ | z ∘ Fin.natAdd ((1 + m) + 1) ∈ Sx} :=
      hSx_def.preimage_coord (Fin.natAdd ((1 + m) + 1))
    have hex : D.IsDefinable {w : Fin ((1 + m) + 1) → ℝ |
        ∃ v' : Fin (1 + m) → ℝ,
          (∀ k : Fin (1 + m), |v' k - w k.castSucc| < w (Fin.last (1 + m))) ∧ v' ∈ Sx} := by
      refine (hClose.inter hSx').exists_append.of_eq (Set.ext fun w ↦ ?_)
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      refine exists_congr fun v' ↦ ?_
      have hr : Fin.append w v' ∘ Fin.natAdd ((1 + m) + 1) = v' :=
        funext (Fin.append_right w v')
      have h1 : (∀ k : Fin (1 + m), |Fin.append w v' (Fin.natAdd ((1 + m) + 1) k) -
          Fin.append w v' (Fin.castAdd (1 + m) k.castSucc)| <
          Fin.append w v' (Fin.castAdd (1 + m) (Fin.last (1 + m)))) ↔
          (∀ k : Fin (1 + m), |v' k - w k.castSucc| < w (Fin.last (1 + m))) := by
        simp only [Fin.append_left, Fin.append_right]
      exact and_congr h1 (by
        change (Fin.append w v' ∘ Fin.natAdd ((1 + m) + 1)) ∈ Sx ↔ v' ∈ Sx
        rw [hr])
    have hpos := Real.OMinimalStructure.IsDefinable.const_lt_coord D 0 (Fin.last (1 + m))
    exact (hpos.compl.union hex).forall_snoc.of_eq (by
      ext v
      simp only [ClSx, Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, Fin.snoc_last,
        Fin.snoc_castSucc, imp_iff_not_or])
  have hCl_iff : ∀ v : Fin (1 + m) → ℝ,
      v ∈ ClSx ↔ (v 0, fun j ↦ v (Fin.natAdd 1 j)) ∈ closure (Y.slice x) := by
    intro v
    rw [Metric.mem_closure_iff]
    constructor
    · intro hv ε hε
      obtain ⟨v', hclose, hv'S⟩ := hv ε hε
      refine ⟨(v' 0, fun j ↦ v' (Fin.natAdd 1 j)), hv'S, ?_⟩
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨by simpa [Real.dist_eq, abs_sub_comm] using hclose 0, ?_⟩
      rw [dist_pi_lt_iff hε]
      intro j
      simpa [Real.dist_eq, abs_sub_comm] using hclose (Fin.natAdd 1 j)
    · intro hv ε hε
      obtain ⟨⟨s', y'⟩, hsy', hdist⟩ := hv ε hε
      rw [Prod.dist_eq, max_lt_iff] at hdist
      refine ⟨Fin.append ![s'] y', fun k ↦ ?_, ?_⟩
      · refine Fin.addCases (fun a ↦ ?_) (fun j ↦ ?_) k
        · fin_cases a
          change |Fin.append ![s'] y' 0 - v 0| < ε
          rw [append_one_zero, Matrix.cons_val_zero]
          simpa [Real.dist_eq, abs_sub_comm] using hdist.1
        · simpa [Real.dist_eq, abs_sub_comm] using (dist_pi_lt_iff hε).mp hdist.2 j
      · change Fin.append (Fin.snoc x (Fin.append ![s'] y' 0))
            (fun j ↦ Fin.append ![s'] y' (Fin.natAdd 1 j)) ∈ Y.locus
        rw [append_one_zero]
        simpa using hsy'
  refine (hClSx_def.sdiff hSx_def).exists_append.of_eq (Set.ext fun u ↦ ?_)
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, SmoothCurvePiece.mem_badSlice_iff]
  refine exists_congr fun c₀ ↦ ?_
  have hr : (fun j : Fin m ↦ Fin.append u c₀ (Fin.natAdd 1 j)) = c₀ :=
    funext (Fin.append_right u c₀)
  rw [hCl_iff, append_one_zero, hr]
  exact and_congr_right fun _ ↦ not_congr (by
    simp only [Sx, SmoothCurvePiece.mem_slice_iff, Set.mem_ofPred_eq, append_one_zero, hr])

/-- For every `SmoothCurvePiece n m` and every parameter `x : Fin n → ℝ`, the set of bad slice
values `Y.badSlice x` is finite. -/
theorem finite_badSlice_smoothCurvePiece {n m : ℕ} (Y : SmoothCurvePiece n m) (x : Fin n → ℝ) :
    (Y.badSlice x).Finite := by
  have hdef := isDefinable_badSlice_anDiv Y x
  have hfupi : (Y.badSlice x).IsFiniteUnionOfPointsAndIntervals := by
    have h1 := hdef.isFiniteUnionOfPointsAndIntervals_fin_one
    have heq : {t : ℝ | ![t] ∈ {u : Fin 1 → ℝ | u 0 ∈ Y.badSlice x}} = Y.badSlice x := by
      ext t; simp
    rwa [heq] at h1
  by_contra hinf
  rw [← Set.Infinite] at hinf
  obtain ⟨a, b, hab, hsub⟩ := hfupi.infinite_iff_exists_Ioo_subset.mp hinf
  let Sx : Set (Fin (1 + m) → ℝ) :=
    {v | Fin.append (Fin.snoc x (v 0)) (fun j ↦ v (Fin.natAdd 1 j)) ∈ Y.locus}
  have hSx_def := isDefinable_sliceVec_anDiv Y x
  obtain ⟨K, hK⟩ := exists_uniform_finite_nsFiber Y
  have hfib : ∀ s ∈ Set.Ioo a b, ({y : Fin m → ℝ | Fin.append ![s] y ∈ Sx}).Finite ∧
      ({y : Fin m → ℝ | Fin.append ![s] y ∈ Sx}).ncard ≤ K := by
    intro s _
    have hsub_ns : {y : Fin m → ℝ | Fin.append ![s] y ∈ Sx} ⊆ Y.nsFiber (Fin.snoc x s) := by
      intro y hy
      have hy' : Fin.append (Fin.snoc x (Fin.append ![s] y 0))
          (fun j ↦ Fin.append ![s] y (Fin.natAdd 1 j)) ∈ Y.locus := hy
      rw [append_one_zero] at hy'
      have hyL : Fin.append (Fin.snoc x s) y ∈ Y.locus := by simpa using hy'
      exact ⟨hyL.2.1, hyL.2.2.1⟩
    exact ⟨(hK (Fin.snoc x s)).1.subset hsub_ns,
      (Set.ncard_le_ncard hsub_ns (hK (Fin.snoc x s)).1).trans (hK (Fin.snoc x s)).2⟩
  obtain ⟨a', b', r, f, ha', hab', hb', hf_cont, hf_iff⟩ :=
    exists_Ioo_eq_iUnion_continuous_graphs K Sx a b hab hSx_def hfib
  let s₀ : ℝ := (a' + b') / 2
  have hs₀ : s₀ ∈ Set.Ioo a' b' := ⟨by dsimp only [s₀]; linarith, by dsimp only [s₀]; linarith⟩
  have hs₀_bad : s₀ ∈ Y.badSlice x := hsub ⟨ha'.trans_lt hs₀.1, hs₀.2.trans_le hb'⟩
  obtain ⟨c₀, hcl, hnot⟩ := hs₀_bad
  obtain ⟨seq, hseq_mem, hseq_tend⟩ := mem_closure_iff_seq_limit.mp hcl
  have hseq1 : Tendsto (fun k ↦ (seq k).1) atTop (𝓝 s₀) :=
    (continuous_fst.continuousAt.tendsto).comp hseq_tend
  have hseq2 : Tendsto (fun k ↦ (seq k).2) atTop (𝓝 c₀) :=
    (continuous_snd.continuousAt.tendsto).comp hseq_tend
  have hev_Ioo : ∀ᶠ k in atTop, (seq k).1 ∈ Set.Ioo a' b' :=
    hseq1.eventually (isOpen_Ioo.mem_nhds hs₀)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_Ioo
  have hidx : ∀ k : ℕ, ∃ i : Fin r, (seq (k + N₀)).2 = f i (seq (k + N₀)).1 := fun k ↦ by
    have hk_in : (seq (k + N₀)).1 ∈ Set.Ioo a' b' := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
    have hmemSx : Fin.append ![(seq (k + N₀)).1] (seq (k + N₀)).2 ∈ Sx := by
      change Fin.append (Fin.snoc x (Fin.append ![(seq (k + N₀)).1] (seq (k + N₀)).2 0))
        (fun j ↦ Fin.append ![(seq (k + N₀)).1] (seq (k + N₀)).2 (Fin.natAdd 1 j)) ∈ Y.locus
      rw [append_one_zero]
      simpa using hseq_mem (k + N₀)
    exact (hf_iff (seq (k + N₀)).1 hk_in (seq (k + N₀)).2).mp hmemSx
  choose idx hidx_eq using hidx
  obtain ⟨i₀, hi₀_inf⟩ := Finite.exists_infinite_fiber idx
  have hfreq : ∃ᶠ k in atTop, idx k = i₀ := by
    rw [Filter.frequently_atTop]
    intro M
    by_contra hall
    push Not at hall
    have hsub_fin : idx ⁻¹' {i₀} ⊆ Finset.range M := fun k hk ↦ by
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      exact hall k (not_lt.mp hge) hk
    exact (Set.infinite_coe_iff.mp hi₀_inf) ((Finset.finite_toSet (Finset.range M)).subset hsub_fin)
  obtain ⟨φ, hφ_mono, hφ_eq⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hshift : Tendsto (fun k ↦ φ k + N₀) atTop atTop :=
    (Filter.tendsto_add_atTop_nat N₀).comp hφ_mono.tendsto_atTop
  have hsub1 : Tendsto (fun k ↦ (seq (φ k + N₀)).1) atTop (𝓝 s₀) := hseq1.comp hshift
  have hsub2 : Tendsto (fun k ↦ (seq (φ k + N₀)).2) atTop (𝓝 c₀) := hseq2.comp hshift
  have hf_at : ContinuousAt (f i₀) s₀ := (hf_cont i₀).continuousAt (isOpen_Ioo.mem_nhds hs₀)
  have hsub_f : Tendsto (fun k ↦ f i₀ (seq (φ k + N₀)).1) atTop (𝓝 (f i₀ s₀)) :=
    hf_at.tendsto.comp hsub1
  have hsub2_eq : (fun k ↦ (seq (φ k + N₀)).2) = fun k ↦ f i₀ (seq (φ k + N₀)).1 :=
    funext fun k ↦ by rw [hidx_eq (φ k), hφ_eq k]
  rw [hsub2_eq] at hsub2
  have hc₀_eq : c₀ = f i₀ s₀ := tendsto_nhds_unique hsub2 hsub_f
  have hinSx : Fin.append ![s₀] (f i₀ s₀) ∈ Sx := (hf_iff s₀ hs₀ (f i₀ s₀)).mpr ⟨i₀, rfl⟩
  have hinSlice : (s₀, c₀) ∈ Y.slice x := by
    rw [hc₀_eq]
    have h' : Fin.append (Fin.snoc x (Fin.append ![s₀] (f i₀ s₀) 0))
        (fun j ↦ Fin.append ![s₀] (f i₀ s₀) (Fin.natAdd 1 j)) ∈ Y.locus := hinSx
    rw [append_one_zero] at h'
    simpa using h'
  exact hnot hinSlice

end Real
