/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CompletelyMonotone.Schoenberg
public import PaperLib.Analysis.KasparovAssembly.GroupCStar
public import PaperLib.GroupTheory.Presentation.Length
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import TauCeti.GroupTheory.FreeGroup.Linear

/-!
# Free-Group Harmonic Analysis and Residual Finiteness

This module develops foundational harmonic-analytic and group-theoretic properties of free groups
needed in the study of reduced group and étale groupoid $C^*$-algebras:

1. **Finiteness of word-length balls**: using `FreeGroup.wordLength` from
   `PaperLib.GroupTheory.Presentation.Length`, every ball and sphere is finite for `[Finite α]`.
2. **Conditional negative definiteness of word length (Haagerup 1979)**: elementary tree-edge
   symmetric-difference proof that `(g, h) ↦ (FreeGroup.wordLength (g * h⁻¹) : ℝ)` is conditionally
   negative definite on `FreeGroup α`, yielding positive-semidefinite exponential kernels
   $\mathrm{e}^{-t |g h^{-1}|}$ via Schoenberg's theorem.
3. **Kesten's spectral bound on `FreeGroup (Fin 2)`**: the simple random-walk Markov operator
   $M = \frac{1}{4}(\lambda_a + \lambda_{a^{-1}} + \lambda_b + \lambda_{b^{-1}})$ on
   $\ell^2(\mathbb{F}_2, \mathbb{C})$ is self-adjoint and satisfies $\|M\| \le \sqrt{3}/2$, proved
   via a weighted Schur test on the Cayley tree.
4. **Haagerup's inequality on `FreeGroup (Fin 2)`**: the left-convolution operator
   $\lambda(f) = \sum_{g} f(g)\,\lambda_g$ for $f : \mathbb{F}_2 \to_0 \mathbb{C}$ satisfies
   $$\|\lambda(f)\| \le 2 \sqrt{\sum_{g \in \mathrm{supp}(f)} |f(g)|^2 (1 + |g|)^4},$$
   proved from the exact reduced-word cancellation bound on spheres.
5. **Explicit residual finiteness of `FreeGroup (Fin 2)`**: principal congruence subgroups obtained
   from Sanov's faithful embedding $\mathbb{F}_2 \hookrightarrow \mathrm{SL}_2(\mathbb{Z})$ reduced
   modulo $2^{n+1}$ form an antitone normal chain of finite-index subgroups with trivial
   intersection, together with infinitude of $\mathbb{F}_2$.

## Main declarations

* `FreeGroup.finite_wordLength_le`, `FreeGroup.finite_wordLength_eq`.
* `FreeGroup.isConditionallyNegDef_wordLength`, `FreeGroup.posSemidef_exp_neg_mul_wordLength`.
* `CStarAlgebra.EtaleGroupoid.freeGroupFinTwoMarkov`,
  `CStarAlgebra.EtaleGroupoid.freeGroupFinTwoMarkov_def`,
  `CStarAlgebra.EtaleGroupoid.freeGroupFinTwoMarkov_apply`,
  `CStarAlgebra.EtaleGroupoid.isSelfAdjoint_freeGroupFinTwoMarkov`,
  `CStarAlgebra.EtaleGroupoid.norm_freeGroupFinTwoMarkov_le`.
* `CStarAlgebra.EtaleGroupoid.leftConvFreeGroup`,
  `CStarAlgebra.EtaleGroupoid.leftConvFreeGroup_def`,
  `CStarAlgebra.EtaleGroupoid.leftConvFreeGroup_zero`,
  `CStarAlgebra.EtaleGroupoid.leftConvFreeGroup_single`,
  `CStarAlgebra.EtaleGroupoid.leftConvFreeGroup_add`,
  `CStarAlgebra.EtaleGroupoid.leftConvFreeGroup_smul`,
  `CStarAlgebra.EtaleGroupoid.leftConvFreeGroup_apply`,
  `CStarAlgebra.EtaleGroupoid.haagerup_ineq_freeGroup_finTwo`.
* `CStarAlgebra.EtaleGroupoid.sanovHom`,
  `CStarAlgebra.EtaleGroupoid.freeGroupFinTwoCongruenceHom`,
  `CStarAlgebra.EtaleGroupoid.freeGroupFinTwoCongruence`,
  `CStarAlgebra.EtaleGroupoid.freeGroupFinTwoCongruence_def`,
  `CStarAlgebra.EtaleGroupoid.mem_freeGroupFinTwoCongruence_iff`,
  `CStarAlgebra.EtaleGroupoid.freeGroupFinTwoCongruence_normal`,
  `CStarAlgebra.EtaleGroupoid.freeGroupFinTwoCongruence_finite_quotient`,
  `CStarAlgebra.EtaleGroupoid.freeGroupFinTwoCongruence_antitone`,
  `CStarAlgebra.EtaleGroupoid.freeGroupFinTwoCongruence_iInter`,
  `CStarAlgebra.EtaleGroupoid.freeGroupFinTwo_infinite`.

## References

* Adam H. Fuller, Pradyut Karmakar, *Fourier coefficients and rapid decay in reduced groupoid
  C*-algebras*, arXiv:2412.05410 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder ENNReal MatrixGroups

namespace FreeGroup

/-! ### Finiteness of Word-Length Balls on `FreeGroup α` -/

section WordLength

/-- Every word-length ball `{g : FreeGroup α | wordLength g ≤ R}` is finite when `α` is finite. -/
theorem finite_wordLength_le {α : Type*} [Finite α] (R : ℕ) :
    {g : FreeGroup α | wordLength g ≤ R}.Finite := by
  classical
  have hL : {L : List (α × Bool) | L.length ≤ R}.Finite := by
    refine ((Set.finite_Iic R).biUnion fun n _ ↦
      Set.finite_range (List.ofFn : (Fin n → α × Bool) → List (α × Bool))).subset ?_
    exact fun L hLen ↦ Set.mem_biUnion hLen ⟨L.get, List.ofFn_get L⟩
  exact (hL.preimage (Set.injOn_of_injective FreeGroup.toWord_injective)).subset fun g hg ↦ by
    simpa [wordLength_def] using hg

/-- Every word-length sphere `{g : FreeGroup α | wordLength g = k}` is finite when `α` is
finite. -/
theorem finite_wordLength_eq {α : Type*} [Finite α] (k : ℕ) :
    {g : FreeGroup α | wordLength g = k}.Finite :=
  (finite_wordLength_le k).subset fun _ hg ↦ le_of_eq hg

end WordLength

/-! ### Reduced-Word Cancellation and Conditional Negative Definiteness -/

section ReducedWordCancellation

private lemma isReduced_invRev {α : Type*} {L : List (α × Bool)}
    (hL : FreeGroup.IsReduced L) : FreeGroup.IsReduced (FreeGroup.invRev L) := by
  classical
  rw [FreeGroup.isReduced_iff_reduce_eq, FreeGroup.reduce_invRev, hL.reduce_eq]

private lemma isReduced_tail {α : Type*} {a : α × Bool} {L : List (α × Bool)}
    (hL : FreeGroup.IsReduced (a :: L)) : FreeGroup.IsReduced L :=
  hL.infix (List.infix_cons (List.infix_refl L))

private lemma isReduced_invRev_cons_append_cons {α : Type*}
    {a b : α × Bool} {p q : List (α × Bool)} (hp : FreeGroup.IsReduced (a :: p))
    (hq : FreeGroup.IsReduced (b :: q)) (hab : a ≠ b) :
    FreeGroup.IsReduced (FreeGroup.invRev (a :: p) ++ b :: q) := by
  have h1 : FreeGroup.IsReduced (FreeGroup.invRev p ++ [(a.1, !a.2)]) := by
    simpa [FreeGroup.invRev] using isReduced_invRev hp
  have hpair : FreeGroup.IsReduced ([(a.1, !a.2)] ++ [b]) := by
    rw [List.singleton_append, FreeGroup.isReduced_cons_cons]
    refine ⟨?_, FreeGroup.IsReduced.singleton⟩
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    intro hfst; cases a2 <;> cases b2 <;> simp_all
  have h2 : FreeGroup.IsReduced ((FreeGroup.invRev p ++ [(a.1, !a.2)]) ++ [b]) :=
    FreeGroup.IsReduced.append_overlap h1 hpair (List.cons_ne_nil _ _)
  have h4 := FreeGroup.IsReduced.append_overlap h2 hq (List.cons_ne_nil _ _)
  simpa [FreeGroup.invRev, List.append_assoc] using h4

private lemma exists_common_prefix_decomp {α : Type*}
    {P Q : List (α × Bool)} (hP : FreeGroup.IsReduced P) (hQ : FreeGroup.IsReduced Q) :
    ∃ d P' Q' : List (α × Bool),
      P = d ++ P' ∧ Q = d ++ Q' ∧ FreeGroup.IsReduced (FreeGroup.invRev P' ++ Q') := by
  classical
  induction P generalizing Q with
  | nil => exact ⟨[], [], Q, rfl, rfl, by simpa using hQ⟩
  | cons a P₁ ih =>
    cases Q with
    | nil => exact ⟨[], a :: P₁, [], rfl, rfl, by simpa using isReduced_invRev hP⟩
    | cons b Q₁ =>
      by_cases hab : a = b
      · subst hab
        obtain ⟨d, P', Q', hP₁, hQ₁, hred⟩ := ih (isReduced_tail hP) (isReduced_tail hQ)
        exact ⟨a :: d, P', Q', by simp [hP₁], by simp [hQ₁], hred⟩
      · exact ⟨[], a :: P₁, b :: Q₁, rfl, rfl, isReduced_invRev_cons_append_cons hP hQ hab⟩

private def nonemptyPrefixes {β : Type*} [DecidableEq β] : List β → Finset (List β)
  | [] => ∅
  | a :: L => insert [a] ((nonemptyPrefixes L).image (a :: ·))

private lemma nil_notMem_nonemptyPrefixes {β : Type*} [DecidableEq β] (L : List β) :
    [] ∉ nonemptyPrefixes L := by
  cases L with
  | nil => simp [nonemptyPrefixes]
  | cons a L => simp [nonemptyPrefixes]

private lemma head?_of_mem_nonemptyPrefixes {β : Type*} [DecidableEq β] {a : β} {L u : List β}
    (hu : u ∈ nonemptyPrefixes (a :: L)) : u.head? = some a := by
  simp only [nonemptyPrefixes, Finset.mem_insert, Finset.mem_image] at hu
  rcases hu with rfl | ⟨v, _, rfl⟩ <;> rfl

private lemma singleton_notMem_image_cons_nonemptyPrefixes {β : Type*} [DecidableEq β]
    (a : β) (L : List β) : [a] ∉ (nonemptyPrefixes L).image (a :: ·) := by
  simp only [Finset.mem_image, List.cons.injEq, true_and, not_exists, not_and]
  intro v hv hnil
  exact nil_notMem_nonemptyPrefixes L (hnil ▸ hv)

private lemma card_nonemptyPrefixes {β : Type*} [DecidableEq β] (L : List β) :
    (nonemptyPrefixes L).card = L.length := by
  induction L with
  | nil => simp [nonemptyPrefixes]
  | cons a L ih =>
    rw [nonemptyPrefixes,
      Finset.card_insert_of_notMem (singleton_notMem_image_cons_nonemptyPrefixes a L),
      Finset.card_image_of_injective _ (List.cons_injective (a := a)), ih, List.length_cons]

private lemma card_symmDiff_nonemptyPrefixes_cons {β : Type*} [DecidableEq β]
    (a : β) (L₁ L₂ : List β) :
    (symmDiff (nonemptyPrefixes (a :: L₁)) (nonemptyPrefixes (a :: L₂))).card =
      (symmDiff (nonemptyPrefixes L₁) (nonemptyPrefixes L₂)).card := by
  have h1 := singleton_notMem_image_cons_nonemptyPrefixes a L₁
  have h2 := singleton_notMem_image_cons_nonemptyPrefixes a L₂
  have heq : symmDiff (nonemptyPrefixes (a :: L₁)) (nonemptyPrefixes (a :: L₂)) =
      (symmDiff (nonemptyPrefixes L₁) (nonemptyPrefixes L₂)).image (a :: ·) := by
    ext u
    simp only [nonemptyPrefixes, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro (⟨rfl | ⟨v, hv, rfl⟩, hnot⟩ | ⟨rfl | ⟨v, hv, rfl⟩, hnot⟩)
      · exact absurd (Or.inl rfl) hnot
      · exact ⟨v, Or.inl ⟨hv, fun hv2 ↦ hnot (Or.inr ⟨v, hv2, rfl⟩)⟩, rfl⟩
      · exact absurd (Or.inl rfl) hnot
      · exact ⟨v, Or.inr ⟨hv, fun hv1 ↦ hnot (Or.inr ⟨v, hv1, rfl⟩)⟩, rfl⟩
    · rintro ⟨v, ⟨hv1, hv2⟩ | ⟨hv2, hv1⟩, rfl⟩
      · left
        refine ⟨Or.inr ⟨v, hv1, rfl⟩, ?_⟩
        rintro (hnil | ⟨w, hw, hwv⟩)
        · exact h1 (Finset.mem_image.mpr ⟨v, hv1, hnil⟩)
        · exact hv2 ((List.cons_injective hwv) ▸ hw)
      · right
        refine ⟨Or.inr ⟨v, hv2, rfl⟩, ?_⟩
        rintro (hnil | ⟨w, hw, hwv⟩)
        · exact h2 (Finset.mem_image.mpr ⟨v, hv2, hnil⟩)
        · exact hv1 ((List.cons_injective hwv) ▸ hw)
  rw [heq, Finset.card_image_of_injective _ (List.cons_injective (a := a))]

private lemma reduce_invRev_append_length_eq_card_symmDiff {α : Type*} [DecidableEq α]
    {p q : List (α × Bool)} (hp : FreeGroup.IsReduced p) (hq : FreeGroup.IsReduced q) :
    (FreeGroup.reduce (FreeGroup.invRev p ++ q)).length =
      (symmDiff (nonemptyPrefixes p) (nonemptyPrefixes q)).card := by
  induction p generalizing q with
  | nil =>
    rw [FreeGroup.invRev_empty, List.nil_append, hq.reduce_eq, nonemptyPrefixes,
      ← Finset.bot_eq_empty, bot_symmDiff, card_nonemptyPrefixes]
  | cons a p₁ ih =>
    cases q with
    | nil =>
      rw [List.append_nil, (isReduced_invRev hp).reduce_eq, FreeGroup.invRev_length,
        nonemptyPrefixes, ← Finset.bot_eq_empty, symmDiff_bot, card_nonemptyPrefixes]
    | cons b q₁ =>
      by_cases hab : a = b
      · subst hab
        have hstep : FreeGroup.Red.Step (FreeGroup.invRev (a :: p₁) ++ a :: q₁)
            (FreeGroup.invRev p₁ ++ q₁) := by
          have : FreeGroup.invRev (a :: p₁) ++ a :: q₁ =
              FreeGroup.invRev p₁ ++ (a.1, !a.2) :: (a.1, a.2) :: q₁ := by
            simp [FreeGroup.invRev, List.append_assoc]
          rw [this]
          exact FreeGroup.Red.Step.not_rev
        rw [FreeGroup.reduce.Step.eq hstep, card_symmDiff_nonemptyPrefixes_cons,
          ih (isReduced_tail hp) (isReduced_tail hq)]
      · have hred := isReduced_invRev_cons_append_cons hp hq hab
        have hdisj : Disjoint (nonemptyPrefixes (a :: p₁)) (nonemptyPrefixes (b :: q₁)) := by
          rw [Finset.disjoint_left]
          intro u hua hub
          exact hab (Option.some.inj
            ((head?_of_mem_nonemptyPrefixes hua).symm.trans (head?_of_mem_nonemptyPrefixes hub)))
        have hsymm : symmDiff (nonemptyPrefixes (a :: p₁)) (nonemptyPrefixes (b :: q₁)) =
            nonemptyPrefixes (a :: p₁) ∪ nonemptyPrefixes (b :: q₁) := by
          ext u
          simp only [Finset.mem_symmDiff, Finset.mem_union]
          exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl h1.1) (fun h2 ↦ Or.inr h2.1),
            fun h ↦ h.elim (fun h1 ↦ Or.inl ⟨h1, Finset.disjoint_left.mp hdisj h1⟩)
              (fun h2 ↦ Or.inr ⟨h2, Finset.disjoint_right.mp hdisj h2⟩)⟩
        rw [hred.reduce_eq, hsymm, Finset.card_union_of_disjoint hdisj,
          card_nonemptyPrefixes, card_nonemptyPrefixes, List.length_append,
          FreeGroup.invRev_length]

private lemma wordLength_inv_mul_eq_card_symmDiff {α : Type*} [DecidableEq α]
    (g h : FreeGroup α) :
    wordLength (g⁻¹ * h) =
      (symmDiff (nonemptyPrefixes g.toWord) (nonemptyPrefixes h.toWord)).card := by
  rw [wordLength_def, FreeGroup.toWord_mul, FreeGroup.toWord_inv]
  exact reduce_invRev_append_length_eq_card_symmDiff
    FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord

private lemma isConditionallyNegDef_wordLength_inv_mul {α : Type*} :
    TauCeti.IsConditionallyNegDef (fun g h : FreeGroup α ↦ (wordLength (g⁻¹ * h) : ℝ)) := by
  rw [TauCeti.isConditionallyNegDef_iff]
  refine ⟨fun g h ↦ ?_, fun n x c hc ↦ ?_⟩
  · have hinv : (g⁻¹ * h)⁻¹ = h⁻¹ * g := by simp
    rw [← wordLength_inv (g⁻¹ * h), hinv]
  · classical
    let S : Finset (List (α × Bool)) :=
      Finset.univ.biUnion fun i : Fin n ↦ nonemptyPrefixes (x i).toWord
    let χ : List (α × Bool) → FreeGroup α → ℝ :=
      fun v g ↦ if v ∈ nonemptyPrefixes g.toWord then 1 else 0
    have hK_cnd : TauCeti.IsConditionallyNegDef
        (fun g h : FreeGroup α ↦ ∑ v ∈ S, (χ v g - χ v h) ^ 2) :=
      TauCeti.IsConditionallyNegDef.sum fun v _ ↦ TauCeti.isConditionallyNegDef_sub_sq.comp (χ v)
    have hEq (i j : Fin n) :
        (wordLength ((x i)⁻¹ * x j) : ℝ) = ∑ v ∈ S, (χ v (x i) - χ v (x j)) ^ 2 := by
      rw [wordLength_inv_mul_eq_card_symmDiff]
      have hsub : symmDiff (nonemptyPrefixes (x i).toWord) (nonemptyPrefixes (x j).toWord) ⊆ S := by
        intro v hv
        rw [Finset.mem_symmDiff] at hv
        rcases hv with ⟨hvi, _⟩ | ⟨hvj, _⟩
        · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvi⟩
        · exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hvj⟩
      have hterm (v : List (α × Bool)) :
          (χ v (x i) - χ v (x j)) ^ 2 =
            if v ∈ symmDiff (nonemptyPrefixes (x i).toWord) (nonemptyPrefixes (x j).toWord)
            then (1 : ℝ) else 0 := by
        simp only [χ, Finset.mem_symmDiff]
        by_cases hi : v ∈ nonemptyPrefixes (x i).toWord <;>
          by_cases hj : v ∈ nonemptyPrefixes (x j).toWord <;>
          simp [hi, hj]
      simp_rw [hterm, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsum_eq : (∑ i, ∑ j, c i * c j * (wordLength ((x i)⁻¹ * x j) : ℝ)) =
        ∑ i, ∑ j, c i * c j * ∑ v ∈ S, (χ v (x i) - χ v (x j)) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hEq i j]
    rw [hsum_eq]
    exact hK_cnd.fin_sum_nonpos x hc

/-- **Haagerup (1979)**: the reduced word-length distance `(g, h) ↦ (wordLength (g * h⁻¹) : ℝ)` on
any free group `FreeGroup α` is conditionally negative definite. -/
theorem isConditionallyNegDef_wordLength {α : Type*} :
    TauCeti.IsConditionallyNegDef (fun g h : FreeGroup α ↦ (wordLength (g * h⁻¹) : ℝ)) :=
  (isConditionallyNegDef_wordLength_inv_mul (α := α)).comp Inv.inv |>.congr fun g h ↦ by
    simp only [inv_inv]

/-- By Schoenberg's theorem, the Haagerup exponential kernel
`(g, h) ↦ (Real.exp (-(t * wordLength (g * h⁻¹))) : ℂ)` is positive semidefinite for every
`t ≥ 0`. -/
theorem posSemidef_exp_neg_mul_wordLength {α : Type*} {t : ℝ} (ht : 0 ≤ t) :
    Matrix.PosSemidef
      (fun g h : FreeGroup α ↦ (Real.exp (-(t * (wordLength (g * h⁻¹) : ℝ))) : ℂ)) :=
  (isConditionallyNegDef_wordLength (α := α)).posSemidef_exp_of_nonneg ht

end ReducedWordCancellation

end FreeGroup

/-! ### Kesten's Bound, Haagerup's Inequality, and Residual Finiteness on `FreeGroup (Fin 2)` -/

namespace CStarAlgebra.EtaleGroupoid

/-! #### Kesten's Spectral Bound on `FreeGroup (Fin 2)` -/

section KestenBound

/-- The symmetric simple random-walk Markov operator
$\frac{1}{4}(\lambda_a + \lambda_{a^{-1}} + \lambda_b + \lambda_{b^{-1}})$ on
$\ell^2(\mathbb{F}_2, \mathbb{C})$. -/
noncomputable def freeGroupFinTwoMarkov :
    lp (fun _ : FreeGroup (Fin 2) ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup (Fin 2) ↦ ℂ) 2 :=
  (1 / 4 : ℂ) •
    (PaperLib.leftRegularCLM (FreeGroup (Fin 2)) (FreeGroup.of 0) +
      PaperLib.leftRegularCLM (FreeGroup (Fin 2)) (FreeGroup.of 0)⁻¹ +
      PaperLib.leftRegularCLM (FreeGroup (Fin 2)) (FreeGroup.of 1) +
      PaperLib.leftRegularCLM (FreeGroup (Fin 2)) (FreeGroup.of 1)⁻¹)

/-- Definitional formula for `freeGroupFinTwoMarkov`. -/
lemma freeGroupFinTwoMarkov_def :
    freeGroupFinTwoMarkov =
      (1 / 4 : ℂ) •
        (PaperLib.leftRegularCLM (FreeGroup (Fin 2)) (FreeGroup.of 0) +
          PaperLib.leftRegularCLM (FreeGroup (Fin 2)) (FreeGroup.of 0)⁻¹ +
          PaperLib.leftRegularCLM (FreeGroup (Fin 2)) (FreeGroup.of 1) +
          PaperLib.leftRegularCLM (FreeGroup (Fin 2)) (FreeGroup.of 1)⁻¹) :=
  rfl

@[simp, grind =]
lemma freeGroupFinTwoMarkov_apply (ξ : lp (fun _ : FreeGroup (Fin 2) ↦ ℂ) 2)
    (g : FreeGroup (Fin 2)) :
    freeGroupFinTwoMarkov ξ g =
      (1 / 4 : ℂ) *
        (ξ ((FreeGroup.of 0)⁻¹ * g) + ξ (FreeGroup.of 0 * g) +
          ξ ((FreeGroup.of 1)⁻¹ * g) + ξ (FreeGroup.of 1 * g)) := by
  rw [freeGroupFinTwoMarkov_def]
  simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    PaperLib.leftRegularCLM_apply, inv_inv]

/-- The simple random-walk Markov operator on $\ell^2(\mathbb{F}_2, \mathbb{C})$ is
self-adjoint. -/
theorem isSelfAdjoint_freeGroupFinTwoMarkov : IsSelfAdjoint freeGroupFinTwoMarkov := by
  rw [IsSelfAdjoint, freeGroupFinTwoMarkov_def, star_smul, star_add, star_add, star_add,
    PaperLib.star_leftRegularCLM, PaperLib.star_leftRegularCLM, PaperLib.star_leftRegularCLM,
    PaperLib.star_leftRegularCLM, inv_inv, inv_inv]
  have hstar : star (1 / 4 : ℂ) = (1 / 4 : ℂ) := by norm_num
  rw [hstar]
  congr 1
  abel

private def letterGen (l : Fin 2 × Bool) : FreeGroup (Fin 2) :=
  FreeGroup.mk [l]

private lemma letterGen_inv (l : Fin 2 × Bool) :
    (letterGen l)⁻¹ = letterGen (l.1, !l.2) := by
  simp [letterGen, FreeGroup.invRev]

private lemma freeGroupFinTwoMarkov_eq_sum :
    freeGroupFinTwoMarkov =
      (1 / 4 : ℂ) • ∑ l : Fin 2 × Bool,
        PaperLib.leftRegularCLM (FreeGroup (Fin 2)) (letterGen l) := by
  rw [freeGroupFinTwoMarkov_def]
  congr 1
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool, Fintype.sum_bool]
  have h0f : letterGen (0, false) = (FreeGroup.of (0 : Fin 2))⁻¹ := by
    simp [letterGen, FreeGroup.of, FreeGroup.invRev]
  have h1f : letterGen (1, false) = (FreeGroup.of (1 : Fin 2))⁻¹ := by
    simp [letterGen, FreeGroup.of, FreeGroup.invRev]
  change _ =
    PaperLib.leftRegularCLM (FreeGroup (Fin 2)) (FreeGroup.of 0) +
      PaperLib.leftRegularCLM (FreeGroup (Fin 2)) (letterGen (0, false)) +
      (PaperLib.leftRegularCLM (FreeGroup (Fin 2)) (FreeGroup.of 1) +
        PaperLib.leftRegularCLM (FreeGroup (Fin 2)) (letterGen (1, false)))
  rw [h0f, h1f]
  abel

private noncomputable def schurWeight (g : FreeGroup (Fin 2)) : ℝ :=
  (Real.sqrt 3)⁻¹ ^ FreeGroup.wordLength g

private lemma schurWeight_pos (g : FreeGroup (Fin 2)) : 0 < schurWeight g :=
  pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))) _

private lemma wordLength_letterGen_mul (l : Fin 2 × Bool) (g : FreeGroup (Fin 2)) :
    FreeGroup.wordLength (letterGen l * g) =
      if g.toWord.head? = some (l.1, !l.2) then g.toWord.tail.length
      else FreeGroup.wordLength g + 1 := by
  rw [FreeGroup.wordLength_def, letterGen, FreeGroup.toWord_mk_mul_eq]
  split_ifs
  · rfl
  · simp [FreeGroup.wordLength_def]

private lemma schurWeight_ratio_le_sqrt_three (l : Fin 2 × Bool) (g : FreeGroup (Fin 2)) :
    schurWeight (letterGen l * g) / schurWeight g ≤ Real.sqrt 3 := by
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hinv_le : (Real.sqrt 3)⁻¹ ≤ Real.sqrt 3 := by
    rw [inv_le_iff_one_le_mul₀ hs3, hsq]; norm_num
  rw [schurWeight, schurWeight, wordLength_letterGen_mul]
  cases hw : g.toWord with
  | nil =>
    have hg0 : FreeGroup.wordLength g = 0 := by rw [FreeGroup.wordLength_def, hw]; rfl
    simpa only [List.head?_nil, reduceCtorEq, ↓reduceIte, hg0, zero_add, pow_one, pow_zero,
      div_one] using hinv_le
  | cons hd tl =>
    have hglen : FreeGroup.wordLength g = tl.length + 1 := by
      rw [FreeGroup.wordLength_def, hw]; simp
    simp only [List.head?_cons, List.tail_cons, hglen]
    split_ifs
    · rw [pow_succ, div_mul_eq_div_div, div_self (pow_ne_zero _ (inv_ne_zero hs3.ne')),
        one_div, inv_inv]
    · rw [pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero _ (inv_ne_zero hs3.ne'))]
      exact hinv_le

private lemma sum_schurWeight_ratio_le (g : FreeGroup (Fin 2)) :
    ∑ l : Fin 2 × Bool, schurWeight (letterGen l * g) / schurWeight g ≤ 2 * Real.sqrt 3 := by
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h3inv : 3 * (Real.sqrt 3)⁻¹ = Real.sqrt 3 := by
    field_simp [hs3.ne']; linarith
  cases hw : g.toWord with
  | nil =>
    have hg0 : FreeGroup.wordLength g = 0 := by rw [FreeGroup.wordLength_def, hw]; rfl
    have hterm : ∀ l : Fin 2 × Bool,
        schurWeight (letterGen l * g) / schurWeight g = (Real.sqrt 3)⁻¹ := fun l ↦ by
      rw [schurWeight, schurWeight, wordLength_letterGen_mul, hw, hg0]; simp
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul]
    have h4 : (2 * 2 : ℕ) * (Real.sqrt 3)⁻¹ = 4 * (Real.sqrt 3)⁻¹ := by norm_num
    rw [h4]
    have hpos : (0 : ℝ) < (Real.sqrt 3)⁻¹ := inv_pos.mpr hs3
    linarith
  | cons hd tl =>
    have hglen : FreeGroup.wordLength g = tl.length + 1 := by
      rw [FreeGroup.wordLength_def, hw]; simp
    let l₀ : Fin 2 × Bool := (hd.1, !hd.2)
    have hterm : ∀ l : Fin 2 × Bool,
        schurWeight (letterGen l * g) / schurWeight g =
          if l = l₀ then Real.sqrt 3 else (Real.sqrt 3)⁻¹ := fun l ↦ by
      rw [schurWeight, schurWeight, wordLength_letterGen_mul, hw]
      simp only [List.head?_cons, List.tail_cons, hglen, Option.some.injEq]
      have hiff : hd = (l.1, !l.2) ↔ l = l₀ := by
        rcases hd with ⟨a1, b1⟩; rcases l with ⟨a2, b2⟩
        cases b1 <;> cases b2 <;> simp [l₀, eq_comm]
      by_cases hl : l = l₀
      · have hcond : hd = (l.1, !l.2) := hiff.mpr hl
        simp only [hcond, hl, ↓reduceIte]
        rw [pow_succ, div_mul_eq_div_div, div_self (pow_ne_zero _ (inv_ne_zero hs3.ne')),
          one_div, inv_inv]
      · have hcond : ¬ hd = (l.1, !l.2) := fun h ↦ hl (hiff.mp h)
        simp only [hcond, hl, ↓reduceIte]
        rw [pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero _ (inv_ne_zero hs3.ne'))]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hcard1 : (Finset.univ.filter (fun l : Fin 2 × Bool ↦ l = l₀)).card = 1 := by
      have h : ∀ x : Fin 2 × Bool,
          (Finset.univ.filter (fun l : Fin 2 × Bool ↦ l = x)).card = 1 := by
        decide
      exact h l₀
    have hcard2 : (Finset.univ.filter (fun l : Fin 2 × Bool ↦ ¬ l = l₀)).card = 3 := by
      have h : ∀ x : Fin 2 × Bool,
          (Finset.univ.filter (fun l : Fin 2 × Bool ↦ ¬ l = x)).card = 3 := by
        decide
      exact h l₀
    rw [hcard1, hcard2]
    push_cast
    linarith

private lemma summable_schur_ratio (l : Fin 2 × Bool)
    (ζ : lp (fun _ : FreeGroup (Fin 2) ↦ ℂ) 2) :
    Summable (fun g : FreeGroup (Fin 2) ↦
      (schurWeight (letterGen l * g) / schurWeight g) * ‖ζ g‖ ^ 2) := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hζ : Summable (fun g : FreeGroup (Fin 2) ↦ ‖ζ g‖ ^ 2) := by
    simpa using (lp.memℓp ζ).summable hp
  exact Summable.of_nonneg_of_le
    (fun g ↦ mul_nonneg (div_nonneg (schurWeight_pos _).le (schurWeight_pos _).le) (sq_nonneg _))
    (fun g ↦ mul_le_mul_of_nonneg_right (schurWeight_ratio_le_sqrt_three l g) (sq_nonneg _))
    (hζ.mul_left (Real.sqrt 3))

private lemma sum_tsum_schur_ratio_le (ζ : lp (fun _ : FreeGroup (Fin 2) ↦ ℂ) 2) :
    (∑ l : Fin 2 × Bool, ∑' g : FreeGroup (Fin 2),
      (schurWeight (letterGen l * g) / schurWeight g) * ‖ζ g‖ ^ 2) ≤
      (2 * Real.sqrt 3) * ‖ζ‖ ^ 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hζ : Summable (fun g : FreeGroup (Fin 2) ↦ ‖ζ g‖ ^ 2) := by
    simpa using (lp.memℓp ζ).summable hp
  have hζ_norm : ∑' g : FreeGroup (Fin 2), ‖ζ g‖ ^ 2 = ‖ζ‖ ^ 2 := by
    simpa using (lp.norm_rpow_eq_tsum hp ζ).symm
  rw [← Summable.tsum_finsetSum (fun l _ ↦ summable_schur_ratio l ζ)]
  have hpt (g : FreeGroup (Fin 2)) :
      (∑ l : Fin 2 × Bool, (schurWeight (letterGen l * g) / schurWeight g) * ‖ζ g‖ ^ 2) ≤
        (2 * Real.sqrt 3) * ‖ζ g‖ ^ 2 := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_schurWeight_ratio_le g) (sq_nonneg _)
  calc
    ∑' g : FreeGroup (Fin 2), ∑ l : Fin 2 × Bool,
        (schurWeight (letterGen l * g) / schurWeight g) * ‖ζ g‖ ^ 2
      ≤ ∑' g : FreeGroup (Fin 2), (2 * Real.sqrt 3) * ‖ζ g‖ ^ 2 :=
        Summable.tsum_le_tsum hpt (summable_sum fun l _ ↦ summable_schur_ratio l ζ)
          (hζ.mul_left _)
    _ = (2 * Real.sqrt 3) * ‖ζ‖ ^ 2 := by rw [tsum_mul_left, hζ_norm]

private lemma norm_inner_freeGroupFinTwoMarkov_le
    (η ξ : lp (fun _ : FreeGroup (Fin 2) ↦ ℂ) 2) :
    ‖⟪η, freeGroupFinTwoMarkov ξ⟫_ℂ‖ ≤ (Real.sqrt 3 / 4) * (‖η‖ ^ 2 + ‖ξ‖ ^ 2) := by
  have h1 : ‖⟪η, freeGroupFinTwoMarkov ξ⟫_ℂ‖ ≤
      (1 / 4 : ℝ) * ∑ l : Fin 2 × Bool,
        ‖⟪η, PaperLib.leftRegularCLM (FreeGroup (Fin 2)) (letterGen l) ξ⟫_ℂ‖ := by
    rw [freeGroupFinTwoMarkov_eq_sum, FunLike.coe_smul, Pi.smul_apply,
      sum_apply, inner_smul_right, inner_sum, norm_mul]
    have hquarter : ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) := by norm_num
    rw [hquarter]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
  have hstep (l : Fin 2 × Bool) :
      ‖⟪η, PaperLib.leftRegularCLM (FreeGroup (Fin 2)) (letterGen l) ξ⟫_ℂ‖ ≤
        (1 / 2 : ℝ) *
          ((∑' g : FreeGroup (Fin 2),
              (schurWeight (letterGen (l.1, !l.2) * g) / schurWeight g) * ‖η g‖ ^ 2) +
            (∑' h : FreeGroup (Fin 2),
              (schurWeight (letterGen l * h) / schurWeight h) * ‖ξ h‖ ^ 2)) := by
    let l' : Fin 2 × Bool := (l.1, !l.2)
    have hinv_l : (letterGen l)⁻¹ = letterGen l' := letterGen_inv l
    have hinv_l' : (letterGen l')⁻¹ = letterGen l := by simp [l', letterGen_inv]
    have h_inner_sum :
        Summable (fun g : FreeGroup (Fin 2) ↦ ⟪η g, ξ (letterGen l' * g)⟫_ℂ) := by
      have h0 := lp.summable_inner (𝕜 := ℂ) η
        (PaperLib.leftRegularCLM (FreeGroup (Fin 2)) (letterGen l) ξ)
      exact h0.congr fun g ↦ by simp only [PaperLib.leftRegularCLM_apply, hinv_l]
    have h_tsum_le :
        ‖⟪η, PaperLib.leftRegularCLM (FreeGroup (Fin 2)) (letterGen l) ξ⟫_ℂ‖ ≤
          ∑' g : FreeGroup (Fin 2), ‖η g‖ * ‖ξ (letterGen l' * g)‖ := by
      rw [lp.inner_eq_tsum]
      have hrew : (fun g : FreeGroup (Fin 2) ↦
            ⟪η g, PaperLib.leftRegularCLM (FreeGroup (Fin 2)) (letterGen l) ξ g⟫_ℂ) =
          fun g ↦ ⟪η g, ξ (letterGen l' * g)⟫_ℂ := by
        ext g; simp only [PaperLib.leftRegularCLM_apply, hinv_l]
      rw [hrew]
      refine (norm_tsum_le_tsum_norm h_inner_sum.norm).trans_eq ?_
      congr 1; ext g; simp [RCLike.inner_apply, mul_comm]
    have h_a_sum := summable_schur_ratio l' η
    have h_b_eq (g : FreeGroup (Fin 2)) :
        (schurWeight g / schurWeight (letterGen l' * g)) * ‖ξ (letterGen l' * g)‖ ^ 2 =
          (schurWeight (letterGen l * (letterGen l' * g)) / schurWeight (letterGen l' * g)) *
            ‖ξ (letterGen l' * g)‖ ^ 2 := by
      have hg : letterGen l * (letterGen l' * g) = g := by
        rw [← hinv_l', inv_mul_cancel_left]
      rw [hg]
    have h_b_sum : Summable (fun g : FreeGroup (Fin 2) ↦
        (schurWeight g / schurWeight (letterGen l' * g)) * ‖ξ (letterGen l' * g)‖ ^ 2) := by
      have hcomp : Summable ((fun h : FreeGroup (Fin 2) ↦
          (schurWeight (letterGen l * h) / schurWeight h) * ‖ξ h‖ ^ 2) ∘
            Equiv.mulLeft (letterGen l')) :=
        (Equiv.mulLeft (letterGen l')).summable_iff.mpr (summable_schur_ratio l ξ)
      exact hcomp.congr fun g ↦ (h_b_eq g).symm
    have h_pw (g : FreeGroup (Fin 2)) :
        ‖η g‖ * ‖ξ (letterGen l' * g)‖ ≤
          (1 / 2 : ℝ) *
            ((schurWeight (letterGen l' * g) / schurWeight g) * ‖η g‖ ^ 2 +
              (schurWeight g / schurWeight (letterGen l' * g)) * ‖ξ (letterGen l' * g)‖ ^ 2) := by
      set c : ℝ := schurWeight (letterGen l' * g) / schurWeight g
      have hc : 0 < c := div_pos (schurWeight_pos _) (schurWeight_pos _)
      have hcinv : schurWeight g / schurWeight (letterGen l' * g) = c⁻¹ := by simp [c, inv_div]
      rw [hcinv]
      have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
      have hsq : 0 ≤ (Real.sqrt c * ‖η g‖ - (Real.sqrt c)⁻¹ * ‖ξ (letterGen l' * g)‖) ^ 2 :=
        sq_nonneg _
      have hexp : (Real.sqrt c * ‖η g‖ - (Real.sqrt c)⁻¹ * ‖ξ (letterGen l' * g)‖) ^ 2 =
          c * ‖η g‖ ^ 2 + c⁻¹ * ‖ξ (letterGen l' * g)‖ ^ 2 -
            2 * (‖η g‖ * ‖ξ (letterGen l' * g)‖) := by
        calc
          _ = (Real.sqrt c) ^ 2 * ‖η g‖ ^ 2 + ((Real.sqrt c)⁻¹) ^ 2 * ‖ξ (letterGen l' * g)‖ ^ 2 -
                2 * (Real.sqrt c * (Real.sqrt c)⁻¹) * (‖η g‖ * ‖ξ (letterGen l' * g)‖) := by ring
          _ = _ := by
                rw [Real.sq_sqrt hc.le, inv_pow, Real.sq_sqrt hc.le, mul_inv_cancel₀ hsc, mul_one]
      linarith
    have h_sum_norm : Summable (fun g : FreeGroup (Fin 2) ↦ ‖η g‖ * ‖ξ (letterGen l' * g)‖) :=
      h_inner_sum.norm.congr fun g ↦ by simp [RCLike.inner_apply, mul_comm]
    have h_tsum_bound := Summable.tsum_le_tsum h_pw h_sum_norm ((h_a_sum.add h_b_sum).mul_left _)
    rw [tsum_mul_left, h_a_sum.tsum_add h_b_sum] at h_tsum_bound
    have h_cov : (∑' g : FreeGroup (Fin 2),
          (schurWeight g / schurWeight (letterGen l' * g)) * ‖ξ (letterGen l' * g)‖ ^ 2) =
        ∑' h : FreeGroup (Fin 2),
          (schurWeight (letterGen l * h) / schurWeight h) * ‖ξ h‖ ^ 2 := by
      rw [tsum_congr h_b_eq]
      exact (Equiv.mulLeft (letterGen l')).tsum_eq
        (fun h ↦ (schurWeight (letterGen l * h) / schurWeight h) * ‖ξ h‖ ^ 2)
    rw [h_cov] at h_tsum_bound
    exact h_tsum_le.trans h_tsum_bound
  let flip : Fin 2 × Bool ≃ Fin 2 × Bool :=
    { toFun := fun l ↦ (l.1, !l.2)
      invFun := fun l ↦ (l.1, !l.2)
      left_inv := fun ⟨_, b⟩ ↦ by cases b <;> rfl
      right_inv := fun ⟨_, b⟩ ↦ by cases b <;> rfl }
  have hsum_A :
      (∑ l : Fin 2 × Bool, ∑' g : FreeGroup (Fin 2),
        (schurWeight (letterGen (l.1, !l.2) * g) / schurWeight g) * ‖η g‖ ^ 2) ≤
      (2 * Real.sqrt 3) * ‖η‖ ^ 2 := by
    have heq := Fintype.sum_equiv flip
      (fun l ↦ ∑' g : FreeGroup (Fin 2),
        (schurWeight (letterGen (l.1, !l.2) * g) / schurWeight g) * ‖η g‖ ^ 2)
      (fun l ↦ ∑' g : FreeGroup (Fin 2),
        (schurWeight (letterGen l * g) / schurWeight g) * ‖η g‖ ^ 2)
      (fun _ ↦ rfl)
    rw [heq]
    exact sum_tsum_schur_ratio_le η
  have hsum_B := sum_tsum_schur_ratio_le ξ
  have h2 : (∑ l : Fin 2 × Bool,
        ‖⟪η, PaperLib.leftRegularCLM (FreeGroup (Fin 2)) (letterGen l) ξ⟫_ℂ‖) ≤
      Real.sqrt 3 * (‖η‖ ^ 2 + ‖ξ‖ ^ 2) := by
    calc
      ∑ l : Fin 2 × Bool, ‖⟪η, PaperLib.leftRegularCLM (FreeGroup (Fin 2)) (letterGen l) ξ⟫_ℂ‖
        ≤ ∑ l : Fin 2 × Bool, (1 / 2 : ℝ) *
            ((∑' g : FreeGroup (Fin 2),
                (schurWeight (letterGen (l.1, !l.2) * g) / schurWeight g) * ‖η g‖ ^ 2) +
              (∑' h : FreeGroup (Fin 2),
                (schurWeight (letterGen l * h) / schurWeight h) * ‖ξ h‖ ^ 2)) :=
          Finset.sum_le_sum fun l _ ↦ hstep l
      _ = (1 / 2 : ℝ) *
            ((∑ l : Fin 2 × Bool, ∑' g : FreeGroup (Fin 2),
                (schurWeight (letterGen (l.1, !l.2) * g) / schurWeight g) * ‖η g‖ ^ 2) +
              (∑ l : Fin 2 × Bool, ∑' h : FreeGroup (Fin 2),
                (schurWeight (letterGen l * h) / schurWeight h) * ‖ξ h‖ ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ (1 / 2 : ℝ) * ((2 * Real.sqrt 3) * ‖η‖ ^ 2 + (2 * Real.sqrt 3) * ‖ξ‖ ^ 2) := by gcongr
      _ = Real.sqrt 3 * (‖η‖ ^ 2 + ‖ξ‖ ^ 2) := by ring
  calc
    ‖⟪η, freeGroupFinTwoMarkov ξ⟫_ℂ‖
      ≤ (1 / 4 : ℝ) * ∑ l : Fin 2 × Bool,
          ‖⟪η, PaperLib.leftRegularCLM (FreeGroup (Fin 2)) (letterGen l) ξ⟫_ℂ‖ := h1
    _ ≤ (1 / 4 : ℝ) * (Real.sqrt 3 * (‖η‖ ^ 2 + ‖ξ‖ ^ 2)) := by gcongr
    _ = (Real.sqrt 3 / 4) * (‖η‖ ^ 2 + ‖ξ‖ ^ 2) := by ring

/-- **Kesten's spectral bound on `FreeGroup (Fin 2)`**: the operator norm of the simple
random-walk Markov operator on $\ell^2(\mathbb{F}_2, \mathbb{C})$ is at most $\sqrt{3}/2$. -/
theorem norm_freeGroupFinTwoMarkov_le : ‖freeGroupFinTwoMarkov‖ ≤ Real.sqrt 3 / 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ ↦ ?_
  by_cases hT : freeGroupFinTwoMarkov ξ = 0
  · rw [hT, norm_zero]; positivity
  · have hTpos : 0 < ‖freeGroupFinTwoMarkov ξ‖ := norm_pos_iff.mpr hT
    have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr fun hξ ↦ hT (by rw [hξ, map_zero])
    let c : ℝ := ‖ξ‖ / ‖freeGroupFinTwoMarkov ξ‖
    have hc_nonneg : 0 ≤ c := div_nonneg hξpos.le hTpos.le
    let η : lp (fun _ : FreeGroup (Fin 2) ↦ ℂ) 2 := (c : ℂ) • freeGroupFinTwoMarkov ξ
    have hη_norm : ‖η‖ = ‖ξ‖ := by
      simp only [η, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_nonneg, c]
      exact div_mul_cancel₀ ‖ξ‖ hTpos.ne'
    have hinner : ‖⟪η, freeGroupFinTwoMarkov ξ⟫_ℂ‖ = ‖ξ‖ * ‖freeGroupFinTwoMarkov ξ‖ := by
      have hself : ‖⟪freeGroupFinTwoMarkov ξ, freeGroupFinTwoMarkov ξ⟫_ℂ‖ =
          ‖freeGroupFinTwoMarkov ξ‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
          abs_of_nonneg hTpos.le]
      rw [show η = (c : ℂ) • freeGroupFinTwoMarkov ξ from rfl, inner_smul_left,
        Complex.conj_ofReal, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_nonneg, hself]
      dsimp only [c]; field_simp [hTpos.ne']
    have hbound := norm_inner_freeGroupFinTwoMarkov_le η ξ
    rw [hinner, hη_norm] at hbound
    exact le_of_mul_le_mul_left (by linarith :
      ‖ξ‖ * ‖freeGroupFinTwoMarkov ξ‖ ≤ ‖ξ‖ * (Real.sqrt 3 / 2 * ‖ξ‖)) hξpos

end KestenBound

/-! #### Haagerup's Inequality on `FreeGroup (Fin 2)` -/

section HaagerupInequality

/-- Left-convolution operator $\lambda(f) = \sum_{g} f(g)\,\lambda_g$ on
$\ell^2(\mathbb{F}_2, \mathbb{C})$ associated with a finitely supported function
`f : FreeGroup (Fin 2) →₀ ℂ`. -/
noncomputable def leftConvFreeGroup (f : FreeGroup (Fin 2) →₀ ℂ) :
    lp (fun _ : FreeGroup (Fin 2) ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup (Fin 2) ↦ ℂ) 2 :=
  f.sum fun g c ↦ c • PaperLib.leftRegularCLM (FreeGroup (Fin 2)) g

/-- Definitional formula for `leftConvFreeGroup`. -/
lemma leftConvFreeGroup_def (f : FreeGroup (Fin 2) →₀ ℂ) :
    leftConvFreeGroup f = f.sum fun g c ↦ c • PaperLib.leftRegularCLM (FreeGroup (Fin 2)) g :=
  rfl

@[simp, grind =]
lemma leftConvFreeGroup_zero : leftConvFreeGroup 0 = 0 := by
  simp [leftConvFreeGroup_def]

@[simp, grind =]
lemma leftConvFreeGroup_single (g : FreeGroup (Fin 2)) (c : ℂ) :
    leftConvFreeGroup (Finsupp.single g c) = c • PaperLib.leftRegularCLM (FreeGroup (Fin 2)) g := by
  simp [leftConvFreeGroup_def]

@[simp]
lemma leftConvFreeGroup_add (f₁ f₂ : FreeGroup (Fin 2) →₀ ℂ) :
    leftConvFreeGroup (f₁ + f₂) = leftConvFreeGroup f₁ + leftConvFreeGroup f₂ := by
  rw [leftConvFreeGroup_def, leftConvFreeGroup_def, leftConvFreeGroup_def]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _)

@[simp]
lemma leftConvFreeGroup_smul (c : ℂ) (f : FreeGroup (Fin 2) →₀ ℂ) :
    leftConvFreeGroup (c • f) = c • leftConvFreeGroup f := by
  rw [leftConvFreeGroup_def, leftConvFreeGroup_def, Finsupp.sum, Finsupp.sum, Finset.smul_sum]
  rw [Finset.sum_subset (Finsupp.support_smul (b := c) (g := f)) (fun g _ hnot ↦ by
    rw [Finsupp.notMem_support_iff.mp hnot, zero_smul])]
  exact Finset.sum_congr rfl fun g _ ↦ by
    rw [smul_apply, smul_eq_mul, mul_smul]

lemma leftConvFreeGroup_apply (f : FreeGroup (Fin 2) →₀ ℂ)
    (ξ : lp (fun _ : FreeGroup (Fin 2) ↦ ℂ) 2) (x : FreeGroup (Fin 2)) :
    leftConvFreeGroup f ξ x = ∑ g ∈ f.support, f g * ξ (g⁻¹ * x) := by
  rw [leftConvFreeGroup_def, Finsupp.sum, sum_apply, FunLike.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun g _ ↦ by simp [PaperLib.leftRegularCLM_apply]

private lemma exact_cancel_decomp {α : Type*} [DecidableEq α] (g y : FreeGroup α) :
    ∃ t : ℕ,
      t ≤ FreeGroup.wordLength g ∧
      t ≤ FreeGroup.wordLength y ∧
      FreeGroup.wordLength (g * y) + 2 * t = FreeGroup.wordLength g + FreeGroup.wordLength y ∧
      g.toWord.take (FreeGroup.wordLength g - t) =
        (g * y).toWord.take (FreeGroup.wordLength g - t) ∧
      y.toWord.drop t = (g * y).toWord.drop (FreeGroup.wordLength g - t) := by
  obtain ⟨d, P', Q', hPeq, hQeq, hred⟩ := FreeGroup.exists_common_prefix_decomp
    (FreeGroup.isReduced_invRev (FreeGroup.isReduced_toWord (x := g)))
    (FreeGroup.isReduced_toWord (x := y))
  have hg_word : g.toWord = FreeGroup.invRev P' ++ FreeGroup.invRev d := by
    simpa [FreeGroup.invRev_invRev, FreeGroup.invRev_append] using congrArg FreeGroup.invRev hPeq
  have hgy_word : (g * y).toWord = FreeGroup.invRev P' ++ Q' := by
    rw [FreeGroup.toWord_mul, hg_word, hQeq]
    have hmk : FreeGroup.mk ((FreeGroup.invRev P' ++ FreeGroup.invRev d) ++ (d ++ Q')) =
        FreeGroup.mk (FreeGroup.invRev P' ++ Q') := by
      simp [← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
    rw [FreeGroup.reduce.sound hmk, hred.reduce_eq]
  have hglen : FreeGroup.wordLength g = P'.length + d.length := by
    rw [FreeGroup.wordLength_def, hg_word, List.length_append, FreeGroup.invRev_length,
      FreeGroup.invRev_length]
  have hylen : FreeGroup.wordLength y = d.length + Q'.length := by
    rw [FreeGroup.wordLength_def, hQeq, List.length_append]
  have hgylen : FreeGroup.wordLength (g * y) = P'.length + Q'.length := by
    rw [FreeGroup.wordLength_def, hgy_word, List.length_append, FreeGroup.invRev_length]
  refine ⟨d.length, by omega, by omega, by omega, ?_, ?_⟩
  · have hsub : FreeGroup.wordLength g - d.length = (FreeGroup.invRev P').length := by
      rw [FreeGroup.invRev_length]; omega
    rw [hsub, hg_word, hgy_word, List.take_left, List.take_left]
  · have hsub : FreeGroup.wordLength g - d.length = (FreeGroup.invRev P').length := by
      rw [FreeGroup.invRev_length]; omega
    rw [hsub, hQeq, hgy_word, List.drop_left, List.drop_left]

private noncomputable def sphereFinset (r : ℕ) : Finset (FreeGroup (Fin 2)) :=
  (FreeGroup.finite_wordLength_eq (α := Fin 2) r).toFinset

private lemma mem_sphereFinset {r : ℕ} {g : FreeGroup (Fin 2)} :
    g ∈ sphereFinset r ↔ FreeGroup.wordLength g = r := by
  simp [sphereFinset]

private lemma sphere_conv_piece_sq_le
    (h : FreeGroup (Fin 2) →₀ ℂ) (ξ : lp (fun _ : FreeGroup (Fin 2) ↦ ℂ) 2)
    (k m t : ℕ) (htk : t ≤ k) (hkm : k ≤ m + t) :
    let l : ℕ := m + 2 * t - k
    ∑ x ∈ sphereFinset m,
        ‖∑ g ∈ (sphereFinset k).filter (fun g ↦ FreeGroup.wordLength (g⁻¹ * x) = l),
          h g * ξ (g⁻¹ * x)‖ ^ 2 ≤
      (∑ g ∈ sphereFinset k, ‖h g‖ ^ 2) * (∑ y ∈ sphereFinset l, ‖ξ y‖ ^ 2) := by
  intro l
  have hkl : m + 2 * t = k + l := by omega
  let pFun : FreeGroup (Fin 2) → List (Fin 2 × Bool) := fun x ↦ x.toWord.take (k - t)
  let qFun : FreeGroup (Fin 2) → List (Fin 2 × Bool) := fun x ↦ x.toWord.drop (k - t)
  let u : List (Fin 2 × Bool) → ℝ :=
    fun p ↦ ∑ g ∈ (sphereFinset k).filter (fun g ↦ g.toWord.take (k - t) = p), ‖h g‖ ^ 2
  let v : List (Fin 2 × Bool) → ℝ :=
    fun q ↦ ∑ y ∈ (sphereFinset l).filter (fun y ↦ y.toWord.drop t = q), ‖ξ y‖ ^ 2
  have hx_bound (x : FreeGroup (Fin 2)) (hx : x ∈ sphereFinset m) :
      ‖∑ g ∈ (sphereFinset k).filter (fun g ↦ FreeGroup.wordLength (g⁻¹ * x) = l),
          h g * ξ (g⁻¹ * x)‖ ^ 2 ≤ u (pFun x) * v (qFun x) := by
    have hxm : FreeGroup.wordLength x = m := mem_sphereFinset.mp hx
    let Ax : Finset (FreeGroup (Fin 2)) :=
      (sphereFinset k).filter (fun g ↦ FreeGroup.wordLength (g⁻¹ * x) = l)
    have hnorm_le : ‖∑ g ∈ Ax, h g * ξ (g⁻¹ * x)‖ ≤ ∑ g ∈ Ax, ‖h g‖ * ‖ξ (g⁻¹ * x)‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)
    have hsq_le : ‖∑ g ∈ Ax, h g * ξ (g⁻¹ * x)‖ ^ 2 ≤
        (∑ g ∈ Ax, ‖h g‖ ^ 2) * (∑ g ∈ Ax, ‖ξ (g⁻¹ * x)‖ ^ 2) :=
      (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans
        (Finset.sum_mul_sq_le_sq_mul_sq Ax (fun g ↦ ‖h g‖) (fun g ↦ ‖ξ (g⁻¹ * x)‖))
    have hA_sub_u : Ax ⊆ (sphereFinset k).filter (fun g ↦ g.toWord.take (k - t) = pFun x) := by
      intro g hg
      simp only [Ax, Finset.mem_filter, mem_sphereFinset] at hg ⊢
      refine ⟨hg.1, ?_⟩
      obtain ⟨t', _, _, hlen', htake, _⟩ := exact_cancel_decomp g (g⁻¹ * x)
      rw [mul_inv_cancel_left, hxm, hg.1, hg.2] at hlen'
      have ht'eq : t' = t := by omega
      subst ht'eq
      rwa [mul_inv_cancel_left, hg.1] at htake
    have hsum_u : ∑ g ∈ Ax, ‖h g‖ ^ 2 ≤ u (pFun x) :=
      Finset.sum_le_sum_of_subset_of_nonneg hA_sub_u fun _ _ _ ↦ sq_nonneg _
    have hsum_v : ∑ g ∈ Ax, ‖ξ (g⁻¹ * x)‖ ^ 2 ≤ v (qFun x) := by
      let φ : FreeGroup (Fin 2) → FreeGroup (Fin 2) := fun g ↦ g⁻¹ * x
      have hφ_inj : Function.Injective φ := fun _ _ h12 ↦ inv_injective (mul_right_cancel h12)
      have hφ_sub : Ax.image φ ⊆ (sphereFinset l).filter (fun y ↦ y.toWord.drop t = qFun x) := by
        intro y hy
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hy
        simp only [Ax, Finset.mem_filter, mem_sphereFinset] at hg ⊢
        refine ⟨hg.2, ?_⟩
        obtain ⟨t', _, _, hlen', _, hdrop⟩ := exact_cancel_decomp g (g⁻¹ * x)
        rw [mul_inv_cancel_left, hxm, hg.1, hg.2] at hlen'
        have ht'eq : t' = t := by omega
        subst ht'eq
        rwa [mul_inv_cancel_left, hg.1] at hdrop
      calc
        ∑ g ∈ Ax, ‖ξ (g⁻¹ * x)‖ ^ 2
          = ∑ y ∈ Ax.image φ, ‖ξ y‖ ^ 2 :=
            (Finset.sum_image (f := fun y ↦ ‖ξ y‖ ^ 2) fun _ _ _ _ heq ↦ hφ_inj heq).symm
        _ ≤ v (qFun x) :=
            Finset.sum_le_sum_of_subset_of_nonneg hφ_sub fun _ _ _ ↦ sq_nonneg _
    exact hsq_le.trans (mul_le_mul hsum_u hsum_v
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  let Pset : Finset (List (Fin 2 × Bool)) := (sphereFinset m).image pFun
  let Qset : Finset (List (Fin 2 × Bool)) := (sphereFinset m).image qFun
  have hpq_inj : Function.Injective (fun x : FreeGroup (Fin 2) ↦ (pFun x, qFun x)) := by
    intro x₁ x₂ h12
    have hpair : pFun x₁ = pFun x₂ ∧ qFun x₁ = qFun x₂ := Prod.mk.inj h12
    apply FreeGroup.toWord_injective
    rw [← List.take_append_drop (k - t) x₁.toWord, ← List.take_append_drop (k - t) x₂.toWord]
    exact congrArg₂ (· ++ ·) hpair.1 hpair.2
  have hpq_sub : (sphereFinset m).image (fun x ↦ (pFun x, qFun x)) ⊆ Pset ×ˢ Qset := by
    intro pq hpq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hpq
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem pFun hx, Finset.mem_image_of_mem qFun hx⟩
  have hsum_P : ∑ p ∈ Pset, u p ≤ ∑ g ∈ sphereFinset k, ‖h g‖ ^ 2 := calc
    ∑ p ∈ Pset, u p
      ≤ ∑ p ∈ Pset ∪ (sphereFinset k).image (fun g ↦ g.toWord.take (k - t)), u p :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    _ = ∑ g ∈ sphereFinset k, ‖h g‖ ^ 2 :=
        Finset.sum_fiberwise_of_maps_to
          (fun g hg ↦ Finset.mem_union_right Pset (Finset.mem_image_of_mem _ hg)) _
  have hsum_Q : ∑ q ∈ Qset, v q ≤ ∑ y ∈ sphereFinset l, ‖ξ y‖ ^ 2 := calc
    ∑ q ∈ Qset, v q
      ≤ ∑ q ∈ Qset ∪ (sphereFinset l).image (fun y ↦ y.toWord.drop t), v q :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    _ = ∑ y ∈ sphereFinset l, ‖ξ y‖ ^ 2 :=
        Finset.sum_fiberwise_of_maps_to
          (fun y hy ↦ Finset.mem_union_right Qset (Finset.mem_image_of_mem _ hy)) _
  calc
    ∑ x ∈ sphereFinset m,
        ‖∑ g ∈ (sphereFinset k).filter (fun g ↦ FreeGroup.wordLength (g⁻¹ * x) = l),
          h g * ξ (g⁻¹ * x)‖ ^ 2
      ≤ ∑ x ∈ sphereFinset m, u (pFun x) * v (qFun x) := Finset.sum_le_sum hx_bound
    _ = ∑ pq ∈ (sphereFinset m).image (fun x ↦ (pFun x, qFun x)), u pq.1 * v pq.2 :=
        (Finset.sum_image (f := fun pq : List (Fin 2 × Bool) × List (Fin 2 × Bool) ↦
          u pq.1 * v pq.2) fun _ _ _ _ heq ↦ hpq_inj heq).symm
    _ ≤ ∑ pq ∈ Pset ×ˢ Qset, u pq.1 * v pq.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hpq_sub fun _ _ _ ↦
          mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ = (∑ p ∈ Pset, u p) * (∑ q ∈ Qset, v q) := by
        rw [Finset.sum_product]; dsimp only
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ (∑ g ∈ sphereFinset k, ‖h g‖ ^ 2) * (∑ y ∈ sphereFinset l, ‖ξ y‖ ^ 2) :=
        mul_le_mul hsum_P hsum_Q
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma norm_leftConvFreeGroup_sphere_le (k : ℕ) (h : FreeGroup (Fin 2) →₀ ℂ)
    (hh : ∀ g ∈ h.support, FreeGroup.wordLength g = k) :
    ‖leftConvFreeGroup h‖ ≤ ((k : ℝ) + 1) * Real.sqrt (∑ g ∈ h.support, ‖h g‖ ^ 2) := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hsub_k : h.support ⊆ sphereFinset k := fun g hg ↦ mem_sphereFinset.mpr (hh g hg)
  have hnorm_h : ∑ g ∈ sphereFinset k, ‖h g‖ ^ 2 = ∑ g ∈ h.support, ‖h g‖ ^ 2 :=
    (Finset.sum_subset hsub_k fun g _ hnot ↦ by
      rw [Finsupp.notMem_support_iff.mp hnot, norm_zero, zero_pow two_ne_zero]).symm
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ ↦ ?_
  refine lp.norm_le_of_forall_sum_le hp (by positivity) fun s ↦ ?_
  have hrpow2 (r : ℝ) : r ^ (2 : ℝ≥0∞).toReal = r ^ 2 := by norm_num
  simp only [hrpow2]
  let M : ℕ := s.sup FreeGroup.wordLength + 1
  have hs_sub : s ⊆ (Finset.range M).biUnion sphereFinset := fun x hx ↦
    Finset.mem_biUnion.mpr ⟨FreeGroup.wordLength x,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := FreeGroup.wordLength) hx)),
      mem_sphereFinset.mpr rfl⟩
  have hdisj_S : Set.PairwiseDisjoint (Finset.range M : Set ℕ) sphereFinset :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
      hne ((mem_sphereFinset.mp hx₁).symm.trans (mem_sphereFinset.mp hx₂))
  have hm_bound (m : ℕ) :
      ∑ x ∈ sphereFinset m, ‖leftConvFreeGroup h ξ x‖ ^ 2 ≤
        ((k : ℝ) + 1) * (∑ g ∈ sphereFinset k, ‖h g‖ ^ 2) *
          ∑ t ∈ (Finset.range (k + 1)).filter (fun t ↦ k ≤ m + t),
            ∑ y ∈ sphereFinset (m + 2 * t - k), ‖ξ y‖ ^ 2 := by
    let Tm : Finset ℕ := (Finset.range (k + 1)).filter (fun t ↦ k ≤ m + t)
    let piece (x : FreeGroup (Fin 2)) (t : ℕ) : ℂ :=
      ∑ g ∈ (sphereFinset k).filter (fun g ↦ FreeGroup.wordLength (g⁻¹ * x) = m + 2 * t - k),
        h g * ξ (g⁻¹ * x)
    have hTm_card : (Tm.card : ℝ) ≤ (k : ℝ) + 1 := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range (k + 1))
    have hx_split (x : FreeGroup (Fin 2)) (hx : x ∈ sphereFinset m) :
        leftConvFreeGroup h ξ x = ∑ t ∈ Tm, piece x t := by
      have hxm : FreeGroup.wordLength x = m := mem_sphereFinset.mp hx
      rw [leftConvFreeGroup_apply, Finset.sum_subset hsub_k fun g _ hnot ↦ by
        rw [Finsupp.notMem_support_iff.mp hnot, zero_mul]]
      have hfiber : sphereFinset k = Tm.biUnion fun t ↦
          (sphereFinset k).filter (fun g ↦ FreeGroup.wordLength (g⁻¹ * x) = m + 2 * t - k) := by
        ext g
        simp only [Finset.mem_biUnion, Finset.mem_filter, mem_sphereFinset, Tm, Finset.mem_range]
        refine ⟨fun hgk ↦ ?_, fun ⟨_, _, hgk, _⟩ ↦ hgk⟩
        obtain ⟨t, htk, hty, hlen, _, _⟩ := exact_cancel_decomp g (g⁻¹ * x)
        rw [mul_inv_cancel_left, hxm, hgk] at hlen
        exact ⟨t, ⟨by omega, by omega⟩, hgk, by omega⟩
      have hdisj_t : Set.PairwiseDisjoint (Tm : Set ℕ) (fun t ↦
          (sphereFinset k).filter (fun g ↦ FreeGroup.wordLength (g⁻¹ * x) = m + 2 * t - k)) := by
        intro t₁ ht₁ t₂ ht₂ hne
        simp only [Finset.mem_coe, Tm, Finset.mem_filter, Finset.mem_range] at ht₁ ht₂
        exact Finset.disjoint_left.mpr fun g hg₁ hg₂ ↦ by
          simp only [Finset.mem_filter] at hg₁ hg₂
          have heq : m + 2 * t₁ - k = m + 2 * t₂ - k := hg₁.2.symm.trans hg₂.2
          exact hne (by omega)
      conv_lhs => rw [hfiber]
      exact Finset.sum_biUnion hdisj_t
    have hx_sq (x : FreeGroup (Fin 2)) (hx : x ∈ sphereFinset m) :
        ‖leftConvFreeGroup h ξ x‖ ^ 2 ≤ ((k : ℝ) + 1) * ∑ t ∈ Tm, ‖piece x t‖ ^ 2 := by
      rw [hx_split x hx]
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq Tm (fun _ ↦ (1 : ℝ)) (fun t ↦ ‖piece x t‖)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h2
      calc
        ‖∑ t ∈ Tm, piece x t‖ ^ 2
          ≤ (∑ t ∈ Tm, ‖piece x t‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ ≤ (Tm.card : ℝ) * ∑ t ∈ Tm, ‖piece x t‖ ^ 2 := h2
        _ ≤ ((k : ℝ) + 1) * ∑ t ∈ Tm, ‖piece x t‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hTm_card (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    calc
      ∑ x ∈ sphereFinset m, ‖leftConvFreeGroup h ξ x‖ ^ 2
        ≤ ∑ x ∈ sphereFinset m, ((k : ℝ) + 1) * ∑ t ∈ Tm, ‖piece x t‖ ^ 2 :=
          Finset.sum_le_sum hx_sq
      _ = ((k : ℝ) + 1) * ∑ t ∈ Tm, ∑ x ∈ sphereFinset m, ‖piece x t‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ ((k : ℝ) + 1) * ∑ t ∈ Tm,
            (∑ g ∈ sphereFinset k, ‖h g‖ ^ 2) *
              (∑ y ∈ sphereFinset (m + 2 * t - k), ‖ξ y‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht ↦ ?_) (by positivity)
          simp only [Tm, Finset.mem_filter, Finset.mem_range] at ht
          exact sphere_conv_piece_sq_le h ξ k m t (Nat.lt_succ_iff.mp ht.1) ht.2
      _ = ((k : ℝ) + 1) * (∑ g ∈ sphereFinset k, ‖h g‖ ^ 2) *
            ∑ t ∈ Tm, ∑ y ∈ sphereFinset (m + 2 * t - k), ‖ξ y‖ ^ 2 := by
          rw [← Finset.mul_sum, mul_assoc]
  have ht_bound (t : ℕ) (_ : t ∈ Finset.range (k + 1)) :
      ∑ m ∈ (Finset.range M).filter (fun m ↦ k ≤ m + t),
          ∑ y ∈ sphereFinset (m + 2 * t - k), ‖ξ y‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
    let Ms : Finset ℕ := (Finset.range M).filter (fun m ↦ k ≤ m + t)
    have hdisj_m : Set.PairwiseDisjoint (Ms : Set ℕ) (fun m ↦ sphereFinset (m + 2 * t - k)) := by
      intro m₁ hm₁ m₂ hm₂ hne
      simp only [Finset.mem_coe, Ms, Finset.mem_filter] at hm₁ hm₂
      exact Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ by
        have heq : m₁ + 2 * t - k = m₂ + 2 * t - k :=
          (mem_sphereFinset.mp hy₁).symm.trans (mem_sphereFinset.mp hy₂)
        exact hne (by omega)
    rw [← Finset.sum_biUnion hdisj_m]
    simpa [hrpow2] using
      lp.sum_rpow_le_norm_rpow hp ξ (Ms.biUnion fun m ↦ sphereFinset (m + 2 * t - k))
  have hdouble :
      (∑ m ∈ Finset.range M, ∑ t ∈ (Finset.range (k + 1)).filter (fun t ↦ k ≤ m + t),
          ∑ y ∈ sphereFinset (m + 2 * t - k), ‖ξ y‖ ^ 2) ≤ ((k : ℝ) + 1) * ‖ξ‖ ^ 2 := by
    have hswap :
        (∑ m ∈ Finset.range M, ∑ t ∈ (Finset.range (k + 1)).filter (fun t ↦ k ≤ m + t),
            ∑ y ∈ sphereFinset (m + 2 * t - k), ‖ξ y‖ ^ 2) =
        ∑ t ∈ Finset.range (k + 1), ∑ m ∈ (Finset.range M).filter (fun m ↦ k ≤ m + t),
            ∑ y ∈ sphereFinset (m + 2 * t - k), ‖ξ y‖ ^ 2 := by
      simp_rw [Finset.sum_filter]; exact Finset.sum_comm
    rw [hswap]
    exact (Finset.sum_le_sum ht_bound).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
  calc
    ∑ x ∈ s, ‖leftConvFreeGroup h ξ x‖ ^ 2
      ≤ ∑ x ∈ (Finset.range M).biUnion sphereFinset, ‖leftConvFreeGroup h ξ x‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ ↦ sq_nonneg _
    _ = ∑ m ∈ Finset.range M, ∑ x ∈ sphereFinset m, ‖leftConvFreeGroup h ξ x‖ ^ 2 :=
        Finset.sum_biUnion hdisj_S
    _ ≤ ∑ m ∈ Finset.range M, ((k : ℝ) + 1) * (∑ g ∈ sphereFinset k, ‖h g‖ ^ 2) *
          ∑ t ∈ (Finset.range (k + 1)).filter (fun t ↦ k ≤ m + t),
            ∑ y ∈ sphereFinset (m + 2 * t - k), ‖ξ y‖ ^ 2 :=
        Finset.sum_le_sum fun m _ ↦ hm_bound m
    _ = ((k : ℝ) + 1) * (∑ g ∈ sphereFinset k, ‖h g‖ ^ 2) *
          ∑ m ∈ Finset.range M, ∑ t ∈ (Finset.range (k + 1)).filter (fun t ↦ k ≤ m + t),
            ∑ y ∈ sphereFinset (m + 2 * t - k), ‖ξ y‖ ^ 2 := by rw [← Finset.mul_sum]
    _ ≤ ((k : ℝ) + 1) * (∑ g ∈ sphereFinset k, ‖h g‖ ^ 2) * (((k : ℝ) + 1) * ‖ξ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hdouble
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    _ = (((k : ℝ) + 1) * Real.sqrt (∑ g ∈ h.support, ‖h g‖ ^ 2) * ‖ξ‖) ^ 2 := by
        rw [hnorm_h, mul_pow, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        ring

private lemma sum_inv_sq_succ_le_two (N : ℕ) :
    ∑ k ∈ Finset.range N, (((k : ℝ) + 1)⁻¹) ^ 2 ≤ 2 := by
  cases N with
  | zero => simp
  | succ n =>
    have htele (m : ℕ) :
        ∑ k ∈ Finset.range (m + 1), (((k : ℝ) + 1)⁻¹) ^ 2 ≤ 2 - ((m : ℝ) + 1)⁻¹ := by
      induction m with
      | zero => norm_num
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
        have hstep : (((m : ℝ) + 2)⁻¹) ^ 2 ≤ ((m : ℝ) + 1)⁻¹ - ((m : ℝ) + 2)⁻¹ := by
          have h2 : (((m : ℝ) + 2) ^ 2)⁻¹ ≤ (((m : ℝ) + 1) * ((m : ℝ) + 2))⁻¹ :=
            inv_anti₀ (mul_pos hm1 hm2) (by nlinarith)
          have h3 : (((m : ℝ) + 1) * ((m : ℝ) + 2))⁻¹ = ((m : ℝ) + 1)⁻¹ - ((m : ℝ) + 2)⁻¹ := by
            field_simp [hm1.ne', hm2.ne']; ring
          rw [inv_pow]; linarith
        push_cast
        rw [show ((m : ℝ) + 1 + 1) = (m : ℝ) + 2 by ring]
        linarith
    have hpos : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    linarith [htele n]

/-- **Haagerup's inequality on `FreeGroup (Fin 2)`**: for every finitely supported
`f : FreeGroup (Fin 2) →₀ ℂ`, the left-convolution operator on $\ell^2(\mathbb{F}_2, \mathbb{C})$
satisfies
$$\|\lambda(f)\| \le 2 \sqrt{\sum_{g \in \mathrm{supp}(f)} |f(g)|^2 (1 + |g|)^4}.$$ -/
theorem haagerup_ineq_freeGroup_finTwo (f : FreeGroup (Fin 2) →₀ ℂ) :
    ‖leftConvFreeGroup f‖ ≤
      2 * Real.sqrt (∑ g ∈ f.support, ‖f g‖ ^ 2 * (1 + (FreeGroup.wordLength g : ℝ)) ^ 4) := by
  let R : ℕ := f.support.sup FreeGroup.wordLength
  let fk : ℕ → FreeGroup (Fin 2) →₀ ℂ := fun k ↦ f.filter (fun g ↦ FreeGroup.wordLength g = k)
  have hf_eq : f = ∑ k ∈ Finset.range (R + 1), fk k := by
    ext g
    rw [sum_apply]
    by_cases hg : g ∈ f.support
    · have hlt : FreeGroup.wordLength g ∈ Finset.range (R + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := FreeGroup.wordLength) hg))
      rw [Finset.sum_eq_single (FreeGroup.wordLength g)
        (fun k _ hne ↦ by simp [fk, hne.symm]) (fun hnot ↦ absurd hlt hnot)]
      simp [fk]
    · have h0 : f g = 0 := Finsupp.notMem_support_iff.mp hg
      rw [h0]
      exact (Finset.sum_eq_zero fun k _ ↦ by
        simp only [fk, Finsupp.filter_apply]; split_ifs <;> simp [h0]).symm
  have hconv_eq : leftConvFreeGroup f = ∑ k ∈ Finset.range (R + 1), leftConvFreeGroup (fk k) := by
    conv_lhs => rw [hf_eq]
    induction (Finset.range (R + 1)) using Finset.induction_on with
    | empty => simp
    | insert k s hks ih => rw [Finset.sum_insert hks, leftConvFreeGroup_add, ih,
        Finset.sum_insert hks]
  have hfk_supp (k : ℕ) (g : FreeGroup (Fin 2)) (hg : g ∈ (fk k).support) :
      FreeGroup.wordLength g = k := by
    have hg' : g ∈ f.support.filter (fun g ↦ FreeGroup.wordLength g = k) := by
      rwa [Finsupp.support_filter (fun g ↦ FreeGroup.wordLength g = k) f] at hg
    exact (Finset.mem_filter.mp hg').2
  have hfk_sq (k : ℕ) :
      ∑ g ∈ (fk k).support, ‖fk k g‖ ^ 2 =
        ∑ g ∈ f.support.filter (fun g ↦ FreeGroup.wordLength g = k), ‖f g‖ ^ 2 := by
    rw [show (fk k).support = f.support.filter (fun g ↦ FreeGroup.wordLength g = k) from
      Finsupp.support_filter _ f]
    exact Finset.sum_congr rfl fun g hg ↦ by simp [fk, (Finset.mem_filter.mp hg).2]
  have htri : ‖leftConvFreeGroup f‖ ≤
      ∑ k ∈ Finset.range (R + 1),
        ((k : ℝ) + 1) * Real.sqrt (∑ g ∈ (fk k).support, ‖fk k g‖ ^ 2) := by
    rw [hconv_eq]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦
      norm_leftConvFreeGroup_sphere_le k (fk k) (hfk_supp k))
  have hcs_rew :
      (∑ k ∈ Finset.range (R + 1),
          ((k : ℝ) + 1) * Real.sqrt (∑ g ∈ (fk k).support, ‖fk k g‖ ^ 2)) =
      ∑ k ∈ Finset.range (R + 1), (((k : ℝ) + 1)⁻¹) *
        (((k : ℝ) + 1) ^ 2 * Real.sqrt (∑ g ∈ (fk k).support, ‖fk k g‖ ^ 2)) :=
    Finset.sum_congr rfl fun k _ ↦ by
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hk]
  have hsecond :
      (∑ k ∈ Finset.range (R + 1),
          (((k : ℝ) + 1) ^ 2 * Real.sqrt (∑ g ∈ (fk k).support, ‖fk k g‖ ^ 2)) ^ 2) =
      ∑ g ∈ f.support, ‖f g‖ ^ 2 * (1 + (FreeGroup.wordLength g : ℝ)) ^ 4 := by
    have hterm (k : ℕ) :
        (((k : ℝ) + 1) ^ 2 * Real.sqrt (∑ g ∈ (fk k).support, ‖fk k g‖ ^ 2)) ^ 2 =
        ∑ g ∈ f.support.filter (fun g ↦ FreeGroup.wordLength g = k),
          ‖f g‖ ^ 2 * (1 + (FreeGroup.wordLength g : ℝ)) ^ 4 := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), hfk_sq k,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2]; ring
    simp_rw [hterm]
    exact Finset.sum_fiberwise_of_maps_to (fun g hg ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.le_sup (f := FreeGroup.wordLength) hg))) _
  have hsum_nonneg : 0 ≤ ∑ g ∈ f.support, ‖f g‖ ^ 2 * (1 + (FreeGroup.wordLength g : ℝ)) ^ 4 :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hsq_le : ‖leftConvFreeGroup f‖ ^ 2 ≤
      (2 * Real.sqrt
        (∑ g ∈ f.support, ‖f g‖ ^ 2 * (1 + (FreeGroup.wordLength g : ℝ)) ^ 4)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hsum_nonneg]
    calc
      ‖leftConvFreeGroup f‖ ^ 2
        ≤ (∑ k ∈ Finset.range (R + 1),
            ((k : ℝ) + 1) * Real.sqrt (∑ g ∈ (fk k).support, ‖fk k g‖ ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ k ∈ Finset.range (R + 1), (((k : ℝ) + 1)⁻¹) ^ 2) *
            (∑ k ∈ Finset.range (R + 1),
              (((k : ℝ) + 1) ^ 2 * Real.sqrt (∑ g ∈ (fk k).support, ‖fk k g‖ ^ 2)) ^ 2) := by
          rw [hcs_rew]
          exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (∑ k ∈ Finset.range (R + 1), (((k : ℝ) + 1)⁻¹) ^ 2) *
            (∑ g ∈ f.support, ‖f g‖ ^ 2 * (1 + (FreeGroup.wordLength g : ℝ)) ^ 4) := by
          rw [hsecond]
      _ ≤ 2 * (∑ g ∈ f.support, ‖f g‖ ^ 2 * (1 + (FreeGroup.wordLength g : ℝ)) ^ 4) :=
          mul_le_mul_of_nonneg_right (sum_inv_sq_succ_le_two (R + 1)) hsum_nonneg
      _ ≤ 2 ^ 2 * (∑ g ∈ f.support, ‖f g‖ ^ 2 * (1 + (FreeGroup.wordLength g : ℝ)) ^ 4) := by
          linarith
  exact le_of_sq_le_sq hsq_le (by positivity)

end HaagerupInequality

/-! #### Explicit Residual Finiteness of `FreeGroup (Fin 2)` -/

section ResidualFiniteness

/-- Sanov's faithful embedding of `FreeGroup (Fin 2)` into `SL(2, ℤ)` sending the two generators
to the transvections `[[1, 2], [0, 1]]` and `[[1, 0], [2, 1]]`. -/
def sanovHom : FreeGroup (Fin 2) →* SL(2, ℤ) :=
  FreeGroup.lift
    ![Matrix.SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (2 : ℤ),
      Matrix.SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (2 : ℤ)]

/-- Congruence homomorphism `FreeGroup (Fin 2) →* SL(2, ZMod (2 ^ (n + 1)))` obtained by composing
Sanov's faithful embedding into `SL(2, ℤ)` with entrywise reduction modulo `2 ^ (n + 1)`. -/
def freeGroupFinTwoCongruenceHom (n : ℕ) :
    FreeGroup (Fin 2) →* Matrix.SpecialLinearGroup (Fin 2) (ZMod (2 ^ (n + 1))) :=
  (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (2 ^ (n + 1))))).comp sanovHom

/-- The `n`-th principal congruence subgroup of `FreeGroup (Fin 2)`, defined as the kernel of
`freeGroupFinTwoCongruenceHom n`. -/
def freeGroupFinTwoCongruence (n : ℕ) : Subgroup (FreeGroup (Fin 2)) :=
  (freeGroupFinTwoCongruenceHom n).ker

/-- Definitional formula for `freeGroupFinTwoCongruence`. -/
lemma freeGroupFinTwoCongruence_def (n : ℕ) :
    freeGroupFinTwoCongruence n = (freeGroupFinTwoCongruenceHom n).ker :=
  rfl

@[simp, grind =]
lemma mem_freeGroupFinTwoCongruence_iff (n : ℕ) (g : FreeGroup (Fin 2)) :
    g ∈ freeGroupFinTwoCongruence n ↔ freeGroupFinTwoCongruenceHom n g = 1 :=
  Iff.rfl

private lemma mem_freeGroupFinTwoCongruence_iff_dvd (n : ℕ) (g : FreeGroup (Fin 2)) :
    g ∈ freeGroupFinTwoCongruence n ↔
      ∀ i j : Fin 2,
        ((2 ^ (n + 1) : ℕ) : ℤ) ∣
          ((sanovHom g : Matrix (Fin 2) (Fin 2) ℤ) i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j) := by
  rw [mem_freeGroupFinTwoCongruence_iff, freeGroupFinTwoCongruenceHom, MonoidHom.comp_apply,
    Matrix.SpecialLinearGroup.ext_iff]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  simp only [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
    Int.coe_castRingHom, Matrix.SpecialLinearGroup.coe_one]
  have h1 : ((1 : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ (n + 1)))) i j) =
      (((1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ZMod (2 ^ (n + 1))) := by
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [h1, ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Each congruence subgroup `freeGroupFinTwoCongruence n` is normal in `FreeGroup (Fin 2)`. -/
theorem freeGroupFinTwoCongruence_normal (n : ℕ) :
    (freeGroupFinTwoCongruence n).Normal :=
  MonoidHom.normal_ker (freeGroupFinTwoCongruenceHom n)

/-- Normality typeclass instance for `freeGroupFinTwoCongruence n`. -/
instance instNormalFreeGroupFinTwoCongruence (n : ℕ) :
    (freeGroupFinTwoCongruence n).Normal :=
  freeGroupFinTwoCongruence_normal n

/-- Each quotient `FreeGroup (Fin 2) ⧸ freeGroupFinTwoCongruence n` is finite. -/
theorem freeGroupFinTwoCongruence_finite_quotient (n : ℕ) :
    Finite (FreeGroup (Fin 2) ⧸ freeGroupFinTwoCongruence n) := by
  have : NeZero (2 ^ (n + 1)) := ⟨by positivity⟩
  exact Finite.of_equiv _
    (QuotientGroup.quotientKerEquivRange (freeGroupFinTwoCongruenceHom n)).symm.toEquiv

/-- The congruence subgroups `freeGroupFinTwoCongruence n` form a descending chain. -/
theorem freeGroupFinTwoCongruence_antitone : Antitone freeGroupFinTwoCongruence := by
  intro m n hmn g hg
  rw [mem_freeGroupFinTwoCongruence_iff_dvd] at hg ⊢
  have hdvd : ((2 ^ (m + 1) : ℕ) : ℤ) ∣ ((2 ^ (n + 1) : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 (Nat.add_le_add_right hmn 1))
  exact fun i j ↦ dvd_trans hdvd (hg i j)

/-- The congruence subgroups `freeGroupFinTwoCongruence n` intersect trivially, witnessing explicit
residual finiteness of `FreeGroup (Fin 2)`. -/
theorem freeGroupFinTwoCongruence_iInter :
    (⋂ n : ℕ, (freeGroupFinTwoCongruence n : Set (FreeGroup (Fin 2)))) = {1} := by
  refine Set.Subset.antisymm ?_ ?_
  · intro g hg
    rw [Set.mem_iInter] at hg
    rw [Set.mem_singleton_iff]
    apply TauCeti.injective_freeGroup_lift_transvection_two
    change sanovHom g = sanovHom 1
    rw [map_one]
    ext i j
    have hdvd : ∀ n : ℕ, ((2 ^ (n + 1) : ℕ) : ℤ) ∣
        ((sanovHom g : Matrix (Fin 2) (Fin 2) ℤ) i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j) :=
      fun n ↦ (mem_freeGroupFinTwoCongruence_iff_dvd n g).mp (hg n) i j
    set d : ℤ := (sanovHom g : Matrix (Fin 2) (Fin 2) ℤ) i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j
    have hd0 : d = 0 := by
      by_contra hne
      have hpos : 0 < d.natAbs := Int.natAbs_pos.mpr hne
      have hdiv_nat : 2 ^ (d.natAbs + 1) ∣ d.natAbs := Int.natCast_dvd.mp (hdvd d.natAbs)
      have hle : 2 ^ (d.natAbs + 1) ≤ d.natAbs := Nat.le_of_dvd hpos hdiv_nat
      have hlt : d.natAbs + 1 < 2 ^ (d.natAbs + 1) := Nat.lt_two_pow_self
      omega
    exact sub_eq_zero.mp hd0
  · intro g hg
    rw [Set.mem_singleton_iff] at hg
    subst hg
    exact Set.mem_iInter.mpr fun n ↦ (freeGroupFinTwoCongruence n).one_mem

/-- The free group on two generators `FreeGroup (Fin 2)` is infinite. -/
theorem freeGroupFinTwo_infinite : Infinite (FreeGroup (Fin 2)) :=
  Infinite.of_injective (fun n : ℕ ↦ FreeGroup.of (0 : Fin 2) ^ n)
    (Function.LeftInverse.injective (FreeGroup.wordLength_of_pow (0 : Fin 2)))

end ResidualFiniteness

end CStarAlgebra.EtaleGroupoid
