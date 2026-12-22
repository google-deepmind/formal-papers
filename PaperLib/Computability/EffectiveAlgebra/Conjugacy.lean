module

public import PaperLib.Computability.EffectiveAlgebra.Presentation
public import Mathlib.GroupTheory.FinitelyPresentedGroup

import Mathlib.GroupTheory.Generators

/-!
# Recursively Presented Groups, Conjugacy Problems, Frattini Embeddings, and Boone--Higman

Intrinsic presentation-independent theory of recursively presented groups, solvable word and
conjugacy problems on finitely generated groups, Frattini (conjugacy-separating) embeddings,
Kuznetsov's theorem for finitely presented simple groups, and the canonical open Boone--Higman
Conjecture predicates.

## Main declarations

- Generating-set invariance (`FreeGroup`): `FreeGroup.exists_computable_monoidHom_comp_eq`,
  `FreeGroup.computablePred_comp_of_surjective`, `FreeGroup.rePred_comp_of_surjective`,
  `FreeGroup.computablePred_comp_iff_of_surjective`, `FreeGroup.rePred_comp_iff_of_surjective`,
  `FreeGroup.computablePred_prod_comp_of_surjective`, `FreeGroup.rePred_prod_comp_of_surjective`,
  `FreeGroup.computablePred_prod_comp_iff_of_surjective`,
  `FreeGroup.rePred_prod_comp_iff_of_surjective`.
- Recursively presented groups: `Group.IsRecursivelyPresented` (`_def`, `_iff`, `.fg`,
  `.of_injective`), `MulEquiv.isRecursivelyPresented_iff`,
  `Group.IsFinitelyPresented.isRecursivelyPresented`, `Group.isRecursivelyPresented_iff_rePred_ker`,
  `Group.isRecursivelyPresented_presentedGroup_of_rePred`.
- Solvable word problem: `Group.HasSolvableWordProblem` (`_def`, `_iff`, `.fg`,
  `.isRecursivelyPresented`, `.of_injective`, `.subgroup`),
  `Group.hasSolvableWordProblem_iff_of_surjective`,
  `Group.hasSolvableWordProblem_iff_computablePred_eq_of_surjective`,
  `Group.hasSolvableWordProblem_presentedGroup_iff`, `MulEquiv.hasSolvableWordProblem_iff`,
  `Group.hasSolvableWordProblem_of_isComputableGroup`,
  `Group.hasSolvableWordProblem_iff_exists_isComputableGroup_mulEquiv`,
  `Group.hasSolvableWordProblem_of_finite`.
- Solvable conjugacy problem and Frattini embeddings:
  `PresentedGroup.HasSolvableConjugacyProblem` (`_def`, `_iff`, `.hasSolvableWordProblem`),
  `PresentedGroup.rePred_isConj_mk`, `PresentedGroup.rePred_isConj_mk_of_finite`,
  `Group.HasSolvableConjugacyProblem` (`_def`, `_iff`, `.hasSolvableWordProblem`, `.fg`,
  `.isRecursivelyPresented`), `Group.hasSolvableConjugacyProblem_iff_of_surjective`,
  `Group.hasSolvableConjugacyProblem_presentedGroup_iff`,
  `MulEquiv.hasSolvableConjugacyProblem_iff`,
  `Group.hasSolvableConjugacyProblem_iff_hasSolvableWordProblem`,
  `Group.hasSolvableConjugacyProblem_of_finite`, `Group.IsFrattiniEmbedding` (`_def`, `_iff`,
  `.injective`, `.isConj_iff`, `.mk'`, `.id`, `.comp`, `.hasSolvableConjugacyProblem`),
  `MulEquiv.isFrattiniEmbedding`.
- Kuznetsov's theorem and the Boone--Higman Conjecture:
  `Group.IsFinitelyPresented.hasSolvableWordProblem_of_isSimpleGroup`,
  `Group.hasSolvableWordProblem_of_injective_isSimpleGroup`,
  `Group.BooneHigmanConjectureFor` (`_def`, `_iff`, `_iff_imp`, `.mono`,
  `.exists_fp_simple_embedding`), `Group.BooneHigmanConjecture` (`_def`, `_iff`, `_iff_imp`,
  `.booneHigmanConjectureFor`, `.exists_fp_simple_embedding`, `_iff_univ`).
- Witnesses and benchmarks: `Group.hasSolvableWordProblem_multiplicative_int`,
  `Group.hasSolvableConjugacyProblem_multiplicative_int`,
  `Group.nontrivial_and_hasSolvableConjugacyProblem_multiplicative_int`,
  `Group.not_hasSolvableWordProblem_freeGroup_nat`,
  `Group.exists_injective_not_isFrattiniEmbedding`.

## Source correspondence

- A. V. Kuznetsov, *Uspekhi Mat. Nauk* 13 (1958), 240--241; R. C. Lyndon and P. E. Schupp,
  *Combinatorial Group Theory*, Springer (1977), Ch. IV: solvable word problem for finitely
  presented simple groups, generating-set invariance, and Frattini embeddings.
- W. W. Boone and G. Higman, *J. Austral. Math. Soc.* 18 (1974), 41--53; J. Belk, C. Bleak,
  F. Matucci, and M. C. B. Zaremsky (2023): canonical Boone--Higman Conjecture.

## References

* Alex Bishop, Eduard Schesler, *A branch group with unsolvable conjugacy problem*,
  arXiv:2509.12161 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v w

/-! ### 1. Finite Generating-Set Change Helpers -/

namespace FreeGroup
section GeneratingChange
variable {G α β : Type*} [Group G]

/-- Any `φ : FreeGroup α →* G` over `[Finite α] [Primcodable α]` factors computably through any
surjective `ψ : FreeGroup β →* G` over `[Primcodable β]`. -/
theorem exists_computable_monoidHom_comp_eq [Finite α] [Primcodable α] [Primcodable β]
    (φ : FreeGroup α →* G) {ψ : FreeGroup β →* G} (hψ : Function.Surjective ψ) :
    ∃ τ : FreeGroup α →* FreeGroup β, Computable τ ∧ ψ.comp τ = φ := by
  choose u hu using fun a : α ↦ hψ (φ (FreeGroup.of a))
  exact ⟨FreeGroup.lift u, FreeGroup.computable_lift (Primrec.dom_finite u).to_comp,
    by ext a; simp [hu]⟩

/-- Pullback of `ComputablePred` for `p : G → Prop` along `φ` relative to surjective `ψ`. -/
theorem computablePred_comp_of_surjective [Finite α] [Primcodable α] [Primcodable β]
    (φ : FreeGroup α →* G) {ψ : FreeGroup β →* G} (hψ : Function.Surjective ψ) {p : G → Prop}
    (hp : ComputablePred fun u : FreeGroup β ↦ p (ψ u)) :
    ComputablePred fun w : FreeGroup α ↦ p (φ w) := by
  obtain ⟨τ, hτ, hcomm⟩ := exists_computable_monoidHom_comp_eq φ hψ
  exact ComputablePred.computable_of_manyOneReducible
    ⟨τ, hτ, fun w ↦ by dsimp only; rw [← DFunLike.congr_fun hcomm w]; rfl⟩ hp

/-- Pullback of `REPred` for `p : G → Prop` along `φ` relative to surjective `ψ`. -/
theorem rePred_comp_of_surjective [Finite α] [Primcodable α] [Primcodable β]
    (φ : FreeGroup α →* G) {ψ : FreeGroup β →* G} (hψ : Function.Surjective ψ) {p : G → Prop}
    (hp : REPred fun u : FreeGroup β ↦ p (ψ u)) : REPred fun w : FreeGroup α ↦ p (φ w) := by
  obtain ⟨τ, hτ, hcomm⟩ := exists_computable_monoidHom_comp_eq φ hψ
  exact (PaperLib.REPred.preimage hτ hp).of_eq fun w ↦ by rw [← DFunLike.congr_fun hcomm w]; rfl

/-- Finite `Primcodable` generating-set invariance of `ComputablePred` for unary word predicates. -/
theorem computablePred_comp_iff_of_surjective [Finite α] [Primcodable α] [Finite β] [Primcodable β]
    {φ : FreeGroup α →* G} {ψ : FreeGroup β →* G}
    (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ) (p : G → Prop) :
    (ComputablePred fun w : FreeGroup α ↦ p (φ w)) ↔
      ComputablePred fun u : FreeGroup β ↦ p (ψ u) :=
  ⟨computablePred_comp_of_surjective ψ hφ, computablePred_comp_of_surjective φ hψ⟩

/-- Finite `Primcodable` generating-set invariance of `REPred` for unary word predicates. -/
theorem rePred_comp_iff_of_surjective [Finite α] [Primcodable α] [Finite β] [Primcodable β]
    {φ : FreeGroup α →* G} {ψ : FreeGroup β →* G}
    (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ) (p : G → Prop) :
    (REPred fun w : FreeGroup α ↦ p (φ w)) ↔ REPred fun u : FreeGroup β ↦ p (ψ u) :=
  ⟨rePred_comp_of_surjective ψ hφ, rePred_comp_of_surjective φ hψ⟩

/-- Pullback of `ComputablePred` for `r : G → G → Prop` along `φ` relative to surjective `ψ`. -/
theorem computablePred_prod_comp_of_surjective [Finite α] [Primcodable α] [Primcodable β]
    (φ : FreeGroup α →* G) {ψ : FreeGroup β →* G} (hψ : Function.Surjective ψ) {r : G → G → Prop}
    (hr : ComputablePred fun q : FreeGroup β × FreeGroup β ↦ r (ψ q.1) (ψ q.2)) :
    ComputablePred fun p : FreeGroup α × FreeGroup α ↦ r (φ p.1) (φ p.2) := by
  obtain ⟨τ, hτ, hcomm⟩ := exists_computable_monoidHom_comp_eq φ hψ
  refine ComputablePred.computable_of_manyOneReducible
    ⟨fun p ↦ (τ p.1, τ p.2), (hτ.comp Computable.fst).pair (hτ.comp Computable.snd), fun p ↦ ?_⟩ hr
  dsimp only; rw [← DFunLike.congr_fun hcomm p.1, ← DFunLike.congr_fun hcomm p.2]; rfl

/-- Pullback of `REPred` for `r : G → G → Prop` along `φ` relative to surjective `ψ`. -/
theorem rePred_prod_comp_of_surjective [Finite α] [Primcodable α] [Primcodable β]
    (φ : FreeGroup α →* G) {ψ : FreeGroup β →* G} (hψ : Function.Surjective ψ) {r : G → G → Prop}
    (hr : REPred fun q : FreeGroup β × FreeGroup β ↦ r (ψ q.1) (ψ q.2)) :
    REPred fun p : FreeGroup α × FreeGroup α ↦ r (φ p.1) (φ p.2) := by
  obtain ⟨τ, hτ, hcomm⟩ := exists_computable_monoidHom_comp_eq φ hψ
  refine (PaperLib.REPred.preimage ((hτ.comp Computable.fst).pair (hτ.comp Computable.snd))
    hr).of_eq fun p ↦ ?_
  dsimp only; rw [← DFunLike.congr_fun hcomm p.1, ← DFunLike.congr_fun hcomm p.2]; rfl

/-- Finite `Primcodable` generating-set invariance of `ComputablePred` for binary word relations. -/
theorem computablePred_prod_comp_iff_of_surjective [Finite α] [Primcodable α] [Finite β]
    [Primcodable β] {φ : FreeGroup α →* G} {ψ : FreeGroup β →* G}
    (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ) (r : G → G → Prop) :
    (ComputablePred fun p : FreeGroup α × FreeGroup α ↦ r (φ p.1) (φ p.2)) ↔
      ComputablePred fun q : FreeGroup β × FreeGroup β ↦ r (ψ q.1) (ψ q.2) :=
  ⟨computablePred_prod_comp_of_surjective ψ hφ, computablePred_prod_comp_of_surjective φ hψ⟩

/-- Finite `Primcodable` generating-set invariance of `REPred` for binary word relations. -/
theorem rePred_prod_comp_iff_of_surjective [Finite α] [Primcodable α] [Finite β] [Primcodable β]
    {φ : FreeGroup α →* G} {ψ : FreeGroup β →* G}
    (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ) (r : G → G → Prop) :
    (REPred fun p : FreeGroup α × FreeGroup α ↦ r (φ p.1) (φ p.2)) ↔
      REPred fun q : FreeGroup β × FreeGroup β ↦ r (ψ q.1) (ψ q.2) :=
  ⟨rePred_prod_comp_of_surjective ψ hφ, rePred_prod_comp_of_surjective φ hψ⟩

end GeneratingChange
end FreeGroup

/-! ### 2. Recursively Presented Groups -/

namespace Group

/-- A group `G` is **recursively presented** (or computably enumerably presented) if `G` is
isomorphic to `PresentedGroup S` for some `n : ℕ` and c.e. relator set `S ⊆ FreeGroup (Fin n)`. -/
def IsRecursivelyPresented (G : Type u) [Group G] : Prop :=
  ∃ (n : ℕ) (S : Set (FreeGroup (Fin n))), REPred (· ∈ S) ∧ Nonempty (G ≃* PresentedGroup S)

theorem isRecursivelyPresented_def (G : Type u) [Group G] : IsRecursivelyPresented G =
    ∃ (n : ℕ) (S : Set (FreeGroup (Fin n))), REPred (· ∈ S) ∧ Nonempty (G ≃* PresentedGroup S) :=
  (rfl)

@[simp, grind =] theorem isRecursivelyPresented_iff {G : Type u} [Group G] :
    IsRecursivelyPresented G ↔
      ∃ (n : ℕ) (S : Set (FreeGroup (Fin n))), REPred (· ∈ S) ∧ Nonempty (G ≃* PresentedGroup S) :=
  Iff.rfl

/-- Every recursively presented group is finitely generated. -/
theorem IsRecursivelyPresented.fg {G : Type u} [Group G] (hG : IsRecursivelyPresented G) :
    Group.FG G := by
  obtain ⟨_, S, -, ⟨e⟩⟩ := hG
  have : Group.FG (PresentedGroup S) := Group.fg_of_surjective (PresentedGroup.mk_surjective S)
  exact Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective

/-- Every finitely presented group is recursively presented. -/
theorem IsFinitelyPresented.isRecursivelyPresented {G : Type u} [Group G]
    [Group.IsFinitelyPresented G] : IsRecursivelyPresented G :=
  let ⟨n, S, hSfin, ⟨e⟩⟩ := Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup (G := G)
  ⟨n, S, PaperLib.REPred.finite hSfin, ⟨e⟩⟩

/-- Intrinsic kernel characterization: for `[Finite α] [Primcodable α]` and surjective
`φ : FreeGroup α →* G`, `G` is recursively presented iff `φ.ker` is c.e. in `FreeGroup α`. -/
theorem isRecursivelyPresented_iff_rePred_ker {G α : Type*} [Group G] [Finite α] [Primcodable α]
    {φ : FreeGroup α →* G} (hφ : Function.Surjective φ) :
    IsRecursivelyPresented G ↔ REPred (· ∈ φ.ker) := by
  constructor
  · rintro ⟨n, S, hS, ⟨e⟩⟩
    let ψ : FreeGroup (Fin n) →* G := e.symm.toMonoidHom.comp (PresentedGroup.mk S)
    have hψ : Function.Surjective ψ := e.symm.surjective.comp (PresentedGroup.mk_surjective S)
    have hreψ : REPred fun u : FreeGroup (Fin n) ↦ ψ u = 1 :=
      (PresentedGroup.rePred_mk_eq_one hS).of_eq fun _ ↦
        (map_eq_one_iff e.symm e.symm.injective).symm
    exact (FreeGroup.rePred_comp_of_surjective φ hψ (p := (· = 1)) hreψ).of_eq fun _ ↦
      MonoidHom.mem_ker.symm
  · intro hker
    let eF : FreeGroup (Fin (Nat.card α)) ≃* FreeGroup α :=
      FreeGroup.freeGroupCongr (Finite.equivFin α).symm
    let ψ : FreeGroup (Fin (Nat.card α)) →* G := φ.comp eF.toMonoidHom
    have hψ : Function.Surjective ψ := hφ.comp eF.surjective
    have hreψ : REPred (· ∈ (ψ.ker : Set (FreeGroup (Fin (Nat.card α))))) :=
      (FreeGroup.rePred_comp_of_surjective ψ hφ (p := (· = 1))
        (hker.of_eq fun _ ↦ MonoidHom.mem_ker)).of_eq fun _ ↦ MonoidHom.mem_ker.symm
    have hnc : Subgroup.normalClosure (ψ.ker : Set (FreeGroup (Fin (Nat.card α)))) = ψ.ker :=
      Subgroup.normalClosure_eq_self ψ.ker
    exact ⟨Nat.card α, (ψ.ker : Set (FreeGroup (Fin (Nat.card α)))), hreψ,
      ⟨(QuotientGroup.quotientKerEquivOfSurjective ψ hψ).symm.trans
        (QuotientGroup.quotientMulEquivOfEq hnc.symm)⟩⟩

/-- For `[Finite α] [Primcodable α]`, `PresentedGroup rels` is recursively presented whenever
`rels` is computably enumerable. -/
theorem isRecursivelyPresented_presentedGroup_of_rePred {α : Type*} [Finite α] [Primcodable α]
    {rels : Set (FreeGroup α)} (hrels : REPred (· ∈ rels)) :
    IsRecursivelyPresented (PresentedGroup rels) :=
  (isRecursivelyPresented_iff_rePred_ker (PresentedGroup.mk_surjective rels)).mpr
    ((PresentedGroup.rePred_mk_eq_one hrels).of_eq fun _ ↦ MonoidHom.mem_ker.symm)

/-- Every finitely generated group embedding into a recursively presented group is recursively
presented. -/
theorem IsRecursivelyPresented.of_injective {G : Type u} {H : Type v} [Group G] [Group H]
    [Group.FG G] (hH : IsRecursivelyPresented H) {f : G →* H} (hf : Function.Injective f) :
    IsRecursivelyPresented G := by
  obtain ⟨_, ⟨P⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp ‹Group.FG G›
  obtain ⟨_, ⟨Q⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp hH.fg
  have hreQ : REPred fun u ↦ Q.lift u = 1 :=
    ((isRecursivelyPresented_iff_rePred_ker Q.lift_surjective).mp hH).of_eq fun _ ↦
      MonoidHom.mem_ker
  refine (isRecursivelyPresented_iff_rePred_ker P.lift_surjective).mpr
    ((FreeGroup.rePred_comp_of_surjective (f.comp P.lift) Q.lift_surjective (p := (· = 1))
      hreQ).of_eq fun w ↦ ?_)
  change f (P.lift w) = 1 ↔ w ∈ P.lift.ker
  rw [map_eq_one_iff f hf, MonoidHom.mem_ker]

end Group
/-- Recursive presentability is invariant under multiplicative isomorphism across universes. -/
theorem MulEquiv.isRecursivelyPresented_iff {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) : Group.IsRecursivelyPresented G ↔ Group.IsRecursivelyPresented H :=
  ⟨fun ⟨n, S, hS, ⟨eG⟩⟩ ↦ ⟨n, S, hS, ⟨e.symm.trans eG⟩⟩,
   fun ⟨n, S, hS, ⟨eH⟩⟩ ↦ ⟨n, S, hS, ⟨e.trans eH⟩⟩⟩

/-! ### 3. Solvable Word Problem on Finitely Generated Groups -/

namespace Group
/-- A group `G` has **solvable word problem** if it admits a finite generating surjection
`φ : FreeGroup (Fin n) →* G` whose triviality predicate `w ↦ φ w = 1` is computable. -/
def HasSolvableWordProblem (G : Type u) [Group G] : Prop :=
  ∃ (n : ℕ) (φ : FreeGroup (Fin n) →* G), Function.Surjective φ ∧ ComputablePred (fun w ↦ φ w = 1)

theorem hasSolvableWordProblem_def (G : Type u) [Group G] : HasSolvableWordProblem G =
    ∃ (n : ℕ) (φ : FreeGroup (Fin n) →* G),
      Function.Surjective φ ∧ ComputablePred (fun w ↦ φ w = 1) := (rfl)

@[simp, grind =] theorem hasSolvableWordProblem_iff {G : Type u} [Group G] :
    HasSolvableWordProblem G ↔ ∃ (n : ℕ) (φ : FreeGroup (Fin n) →* G),
      Function.Surjective φ ∧ ComputablePred (fun w ↦ φ w = 1) := Iff.rfl

/-- Generating-set invariance of `Group.HasSolvableWordProblem` across finite `Primcodable`
generating surjections `φ : FreeGroup α →* G`. -/
theorem hasSolvableWordProblem_iff_of_surjective {G α : Type*} [Group G]
    [Finite α] [Primcodable α] {φ : FreeGroup α →* G} (hφ : Function.Surjective φ) :
    HasSolvableWordProblem G ↔ ComputablePred (fun w : FreeGroup α ↦ φ w = 1) := by
  refine ⟨fun ⟨_, _, hψ, hcomp⟩ ↦
    (FreeGroup.computablePred_comp_iff_of_surjective hφ hψ (· = 1)).mpr hcomp, fun hcomp ↦ ?_⟩
  let eF : FreeGroup (Fin (Nat.card α)) ≃* FreeGroup α :=
    FreeGroup.freeGroupCongr (Finite.equivFin α).symm
  have hψ : Function.Surjective (φ.comp eF.toMonoidHom) := hφ.comp eF.surjective
  exact ⟨Nat.card α, φ.comp eF.toMonoidHom, hψ,
    (FreeGroup.computablePred_comp_iff_of_surjective hψ hφ (· = 1)).mpr hcomp⟩

/-- For `[Finite α] [Primcodable α]` and surjective `φ : FreeGroup α →* G`, `G` has solvable word
problem iff word equality `(u, v) ↦ φ u = φ v` is computable. -/
theorem hasSolvableWordProblem_iff_computablePred_eq_of_surjective {G α : Type*} [Group G]
    [Finite α] [Primcodable α] {φ : FreeGroup α →* G} (hφ : Function.Surjective φ) :
    HasSolvableWordProblem G ↔
      ComputablePred (fun p : FreeGroup α × FreeGroup α ↦ φ p.1 = φ p.2) := by
  rw [hasSolvableWordProblem_iff_of_surjective hφ]
  have hiff : ∀ p : FreeGroup α × FreeGroup α, (φ p.1 = φ p.2) ↔ p.1⁻¹ * p.2 ∈ φ.ker := fun p ↦ by
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, eq_comm]
  exact ⟨fun h ↦ (φ.ker.computablePred_inv_mul_mem_iff.mpr
      (h.of_eq fun _ ↦ MonoidHom.mem_ker.symm)).of_eq fun p ↦ (hiff p).symm,
    fun h ↦ (φ.ker.computablePred_inv_mul_mem_iff.mp (h.of_eq hiff)).of_eq fun _ ↦
      MonoidHom.mem_ker⟩

/-- Bridge between `Group.HasSolvableWordProblem` and `PresentedGroup.HasSolvableWordProblem` on a
finite `Primcodable` alphabet. -/
theorem hasSolvableWordProblem_presentedGroup_iff {α : Type*} [Finite α] [Primcodable α]
    {rels : Set (FreeGroup α)} :
    HasSolvableWordProblem (PresentedGroup rels) ↔ PresentedGroup.HasSolvableWordProblem rels :=
  (hasSolvableWordProblem_iff_of_surjective (PresentedGroup.mk_surjective rels)).trans
    PresentedGroup.hasSolvableWordProblem_iff.symm

/-- Every group with solvable word problem is finitely generated. -/
theorem HasSolvableWordProblem.fg {G : Type u} [Group G] (hG : HasSolvableWordProblem G) :
    Group.FG G := let ⟨_, _, hφ, _⟩ := hG; Group.fg_of_surjective hφ

/-- Every group with solvable word problem is recursively presented. -/
theorem HasSolvableWordProblem.isRecursivelyPresented {G : Type u} [Group G]
    (hG : HasSolvableWordProblem G) : IsRecursivelyPresented G :=
  let ⟨_, _, hφ, hcomp⟩ := hG
  (isRecursivelyPresented_iff_rePred_ker hφ).mpr (hcomp.to_re.of_eq fun _ ↦ MonoidHom.mem_ker.symm)

/-- Solvability of the word problem passes to finitely generated subgroups along injective
homomorphisms. -/
theorem HasSolvableWordProblem.of_injective {G : Type u} {H : Type v} [Group G] [Group H]
    [Group.FG G] (hH : HasSolvableWordProblem H) {f : G →* H} (hf : Function.Injective f) :
    HasSolvableWordProblem G := by
  obtain ⟨m, ⟨P⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp ‹Group.FG G›
  obtain ⟨_, _, hψ, hcomp⟩ := hH
  exact ⟨m, P.lift, P.lift_surjective,
    (FreeGroup.computablePred_comp_of_surjective (f.comp P.lift) hψ (p := (· = 1)) hcomp).of_eq
      fun _ ↦ map_eq_one_iff f hf⟩

/-- Every finitely generated subgroup of a group with solvable word problem has solvable word
problem. -/
theorem HasSolvableWordProblem.subgroup {G : Type u} [Group G] (hG : HasSolvableWordProblem G)
    (K : Subgroup G) [Group.FG K] : HasSolvableWordProblem K := hG.of_injective K.subtype_injective

/-- Every finitely generated computable group has solvable word problem. -/
theorem hasSolvableWordProblem_of_isComputableGroup {G : Type u} [Group G] [Primcodable G]
    [IsComputableGroup G] [Group.FG G] : HasSolvableWordProblem G := by
  obtain ⟨m, ⟨P⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp ‹Group.FG G›
  have hlift : Computable P.lift := FreeGroup.computable_lift (Primrec.dom_finite P.val).to_comp
  exact ⟨m, P.lift, P.lift_surjective,
    (P.lift.computablePred_mem_ker hlift).of_eq fun _ ↦ MonoidHom.mem_ker⟩

end Group
/-- Solvability of the word problem is invariant under multiplicative isomorphism across
universes. -/
theorem MulEquiv.hasSolvableWordProblem_iff {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) : Group.HasSolvableWordProblem G ↔ Group.HasSolvableWordProblem H :=
  ⟨fun ⟨n, φ, hφ, hcomp⟩ ↦ ⟨n, e.toMonoidHom.comp φ, e.surjective.comp hφ,
      hcomp.of_eq fun _ ↦ (map_eq_one_iff e e.injective).symm⟩,
   fun ⟨n, ψ, hψ, hcomp⟩ ↦ ⟨n, e.symm.toMonoidHom.comp ψ, e.symm.surjective.comp hψ,
      hcomp.of_eq fun _ ↦ (map_eq_one_iff e.symm e.symm.injective).symm⟩⟩
namespace Group
/-- **Abstract McKinsey--Rabin--Mal'cev Criterion**: a finitely generated group `G` has solvable
word problem if and only if `G` is isomorphic to a `Primcodable` computable group. -/
theorem hasSolvableWordProblem_iff_exists_isComputableGroup_mulEquiv {G : Type u} [Group G]
    [Group.FG G] : HasSolvableWordProblem G ↔ ∃ (K : Type) (_ : Group K) (_ : Primcodable K)
      (_ : IsComputableGroup K), Nonempty (G ≃* K) := by
  constructor
  · rintro ⟨n, φ, hφ, hcomp⟩
    have hnc : Subgroup.normalClosure (φ.ker : Set (FreeGroup (Fin n))) = φ.ker :=
      Subgroup.normalClosure_eq_self φ.ker
    let eG : G ≃* PresentedGroup (φ.ker : Set (FreeGroup (Fin n))) :=
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm.trans
        (QuotientGroup.quotientMulEquivOfEq hnc.symm)
    have hS : PresentedGroup.HasSolvableWordProblem (φ.ker : Set (FreeGroup (Fin n))) :=
      PresentedGroup.hasSolvableWordProblem_iff.mpr (hcomp.of_eq fun w ↦ by
        rw [PresentedGroup.mk_eq_one_iff, hnc, MonoidHom.mem_ker])
    obtain ⟨K, instPK, instGK, instCG, Φ, -⟩ :=
      (PresentedGroup.hasSolvableWordProblem_iff_exists_isComputableGroup_mulEquiv _).mp hS
    exact ⟨K, instGK, instPK, instCG, ⟨eG.trans Φ⟩⟩
  · rintro ⟨K, _, _, _, ⟨e⟩⟩
    have : Group.FG K := Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
    exact e.hasSolvableWordProblem_iff.mpr hasSolvableWordProblem_of_isComputableGroup
end Group

/-! ### 4. Solvable Conjugacy Problem and Frattini Embeddings -/

namespace PresentedGroup
section ConjugacyProblem
variable {α : Type*} [Primcodable α]

/-- A group presentation `⟨α | rels⟩` (`PresentedGroup rels`) has **solvable conjugacy problem** if
`(u, v) ↦ IsConj (mk rels u) (mk rels v)` is computable on `FreeGroup α × FreeGroup α`. -/
def HasSolvableConjugacyProblem (rels : Set (FreeGroup α)) : Prop :=
  ComputablePred fun p : FreeGroup α × FreeGroup α ↦
    IsConj (PresentedGroup.mk rels p.1) (PresentedGroup.mk rels p.2)

theorem hasSolvableConjugacyProblem_def (rels : Set (FreeGroup α)) :
    HasSolvableConjugacyProblem rels = ComputablePred (fun p : FreeGroup α × FreeGroup α ↦
      IsConj (PresentedGroup.mk rels p.1) (PresentedGroup.mk rels p.2)) := (rfl)

@[simp, grind =] theorem hasSolvableConjugacyProblem_iff {rels : Set (FreeGroup α)} :
    HasSolvableConjugacyProblem rels ↔ ComputablePred fun p : FreeGroup α × FreeGroup α ↦
      IsConj (PresentedGroup.mk rels p.1) (PresentedGroup.mk rels p.2) := Iff.rfl

/-- In any c.e.-presented group (`REPred (· ∈ rels)`), the conjugacy relation on `FreeGroup α` is
computably enumerable. -/
theorem rePred_isConj_mk {rels : Set (FreeGroup α)} (hrels : REPred (· ∈ rels)) :
    REPred fun p : FreeGroup α × FreeGroup α ↦ IsConj (mk rels p.1) (mk rels p.2) := by
  have hpair : Computable fun q : (FreeGroup α × FreeGroup α) × FreeGroup α ↦
      (q.2 * q.1.1 * q.2⁻¹, q.1.2) :=
    ((Computable.snd.mul (Computable.fst.comp Computable.fst)).mul Computable.snd.inv).pair
      (Computable.snd.comp Computable.fst)
  refine (PaperLib.REPred.exists_primcodable
    (PaperLib.REPred.preimage hpair (rePred_mk_eq_mk hrels))).of_eq fun p ↦ ?_
  rw [isConj_iff]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨mk rels c, by simpa [map_mul, map_inv] using hc⟩,
    fun ⟨g, hg⟩ ↦ let ⟨c, hc⟩ := mk_surjective rels g
      ⟨c, by simpa [map_mul, map_inv, hc] using hg⟩⟩

/-- Every finitely related presentation over `[Primcodable α]` has c.e. conjugacy problem. -/
theorem rePred_isConj_mk_of_finite {rels : Set (FreeGroup α)} (hrels : rels.Finite) :
    REPred fun p : FreeGroup α × FreeGroup α ↦ IsConj (mk rels p.1) (mk rels p.2) :=
  rePred_isConj_mk (PaperLib.REPred.finite hrels)

/-- Solvability of the conjugacy problem on a presentation implies solvability of its word
problem. -/
theorem HasSolvableConjugacyProblem.hasSolvableWordProblem {rels : Set (FreeGroup α)}
    (h : HasSolvableConjugacyProblem rels) : HasSolvableWordProblem rels :=
  hasSolvableWordProblem_iff.mpr <| ComputablePred.computable_of_manyOneReducible
    ⟨fun w ↦ (w, 1), Computable.id.pair (Computable.const 1), fun _ ↦ by simp⟩ h

end ConjugacyProblem
end PresentedGroup

namespace Group

/-- A group `G` has **solvable conjugacy problem** if it admits a finite generating surjection
`φ : FreeGroup (Fin n) →* G` for which `(u, v) ↦ IsConj (φ u) (φ v)` is computable. -/
def HasSolvableConjugacyProblem (G : Type u) [Group G] : Prop :=
  ∃ (n : ℕ) (φ : FreeGroup (Fin n) →* G), Function.Surjective φ ∧
    ComputablePred fun p : FreeGroup (Fin n) × FreeGroup (Fin n) ↦ IsConj (φ p.1) (φ p.2)

theorem hasSolvableConjugacyProblem_def (G : Type u) [Group G] :
    HasSolvableConjugacyProblem G = ∃ (n : ℕ) (φ : FreeGroup (Fin n) →* G),
      Function.Surjective φ ∧
        ComputablePred fun p : FreeGroup (Fin n) × FreeGroup (Fin n) ↦ IsConj (φ p.1) (φ p.2) :=
  (rfl)

@[simp, grind =] theorem hasSolvableConjugacyProblem_iff {G : Type u} [Group G] :
    HasSolvableConjugacyProblem G ↔ ∃ (n : ℕ) (φ : FreeGroup (Fin n) →* G),
      Function.Surjective φ ∧
        ComputablePred fun p : FreeGroup (Fin n) × FreeGroup (Fin n) ↦ IsConj (φ p.1) (φ p.2) :=
  Iff.rfl

/-- Generating-set invariance of `Group.HasSolvableConjugacyProblem` across finite `Primcodable`
generating surjections `φ : FreeGroup α →* G`. -/
theorem hasSolvableConjugacyProblem_iff_of_surjective {G α : Type*} [Group G]
    [Finite α] [Primcodable α] {φ : FreeGroup α →* G} (hφ : Function.Surjective φ) :
    HasSolvableConjugacyProblem G ↔
      ComputablePred fun p : FreeGroup α × FreeGroup α ↦ IsConj (φ p.1) (φ p.2) := by
  refine ⟨fun ⟨_, _, hψ, hcomp⟩ ↦
    (FreeGroup.computablePred_prod_comp_iff_of_surjective hφ hψ IsConj).mpr hcomp, fun hcomp ↦ ?_⟩
  let eF : FreeGroup (Fin (Nat.card α)) ≃* FreeGroup α :=
    FreeGroup.freeGroupCongr (Finite.equivFin α).symm
  have hψ : Function.Surjective (φ.comp eF.toMonoidHom) := hφ.comp eF.surjective
  exact ⟨Nat.card α, φ.comp eF.toMonoidHom, hψ,
    (FreeGroup.computablePred_prod_comp_iff_of_surjective hψ hφ IsConj).mpr hcomp⟩

/-- Bridge between `Group.HasSolvableConjugacyProblem` and
`PresentedGroup.HasSolvableConjugacyProblem` on a finite `Primcodable` alphabet. -/
theorem hasSolvableConjugacyProblem_presentedGroup_iff {α : Type*} [Finite α] [Primcodable α]
    {rels : Set (FreeGroup α)} : HasSolvableConjugacyProblem (PresentedGroup rels) ↔
      PresentedGroup.HasSolvableConjugacyProblem rels :=
  (hasSolvableConjugacyProblem_iff_of_surjective (PresentedGroup.mk_surjective rels)).trans
    PresentedGroup.hasSolvableConjugacyProblem_iff.symm

/-- Every group with solvable conjugacy problem has solvable word problem. -/
theorem HasSolvableConjugacyProblem.hasSolvableWordProblem {G : Type u} [Group G]
    (hG : HasSolvableConjugacyProblem G) : HasSolvableWordProblem G :=
  let ⟨n, φ, hφ, hcomp⟩ := hG
  ⟨n, φ, hφ, ComputablePred.computable_of_manyOneReducible
    ⟨fun w ↦ (w, 1), Computable.id.pair (Computable.const 1), fun _ ↦ by simp⟩ hcomp⟩

/-- Every group with solvable conjugacy problem is finitely generated. -/
theorem HasSolvableConjugacyProblem.fg {G : Type u} [Group G]
    (hG : HasSolvableConjugacyProblem G) : Group.FG G := hG.hasSolvableWordProblem.fg

/-- Every group with solvable conjugacy problem is recursively presented. -/
theorem HasSolvableConjugacyProblem.isRecursivelyPresented {G : Type u} [Group G]
    (hG : HasSolvableConjugacyProblem G) : IsRecursivelyPresented G :=
  hG.hasSolvableWordProblem.isRecursivelyPresented

/-- In a commutative group, solvability of the conjugacy problem is equivalent to solvability of
the word problem. -/
theorem hasSolvableConjugacyProblem_iff_hasSolvableWordProblem {G : Type u} [CommGroup G] :
    HasSolvableConjugacyProblem G ↔ HasSolvableWordProblem G := by
  refine ⟨HasSolvableConjugacyProblem.hasSolvableWordProblem, fun ⟨n, φ, hφ, hcomp⟩ ↦ ?_⟩
  have heq := (hasSolvableWordProblem_iff_computablePred_eq_of_surjective hφ).mp ⟨n, φ, hφ, hcomp⟩
  exact ⟨n, φ, hφ, heq.of_eq fun _ ↦ isConj_iff_eq.symm⟩

/-- Every finite group has solvable conjugacy problem. -/
theorem hasSolvableConjugacyProblem_of_finite {G : Type u} [Group G] [Finite G] :
    HasSolvableConjugacyProblem G := by
  classical
  let e : Fin (Nat.card G) ≃ G := (Finite.equivFin G).symm
  let φ : FreeGroup (Fin (Nat.card G)) →* G := FreeGroup.lift e
  have hφ : Function.Surjective φ := fun g ↦ ⟨FreeGroup.of (e.symm g), by simp [φ]⟩
  let _ : Primcodable G := Primcodable.ofEquiv (Fin (Nat.card G)) e.symm
  have : IsComputableGroup G :=
    { computable_mul := (Primrec.dom_finite (Function.uncurry ((· * ·) : G → G → G))).to₂.to_comp
      computable_inv := (Primrec.dom_finite (Inv.inv : G → G)).to_comp }
  have hφ_comp : Computable φ := FreeGroup.computable_lift (Primrec.dom_finite e).to_comp
  have hconjG : ComputablePred fun q : G × G ↦ IsConj q.1 q.2 :=
    (Primrec.dom_finite fun q : G × G ↦ decide (IsConj q.1 q.2)).to_comp.computablePred
  exact ⟨Nat.card G, φ, hφ, ComputablePred.computable_of_manyOneReducible
    ⟨fun p ↦ (φ p.1, φ p.2), (hφ_comp.comp Computable.fst).pair (hφ_comp.comp Computable.snd),
      fun _ ↦ Iff.rfl⟩ hconjG⟩

/-- Every finite group has solvable word problem. -/
theorem hasSolvableWordProblem_of_finite {G : Type u} [Group G] [Finite G] :
    HasSolvableWordProblem G :=
  (hasSolvableConjugacyProblem_of_finite (G := G)).hasSolvableWordProblem

/-- A group homomorphism `f : G →* H` is a **Frattini embedding** (or conjugacy-separating
embedding) if `f` is injective and `IsConj g k ↔ IsConj (f g) (f k)` for all `g, k : G`. -/
def IsFrattiniEmbedding {G : Type u} {H : Type v} [Group G] [Group H] (f : G →* H) : Prop :=
  Function.Injective f ∧ ∀ g k : G, IsConj g k ↔ IsConj (f g) (f k)

theorem isFrattiniEmbedding_def {G : Type u} {H : Type v} [Group G] [Group H] (f : G →* H) :
    IsFrattiniEmbedding f = (Function.Injective f ∧ ∀ g k : G, IsConj g k ↔ IsConj (f g) (f k)) :=
  (rfl)

@[simp, grind =] theorem isFrattiniEmbedding_iff {G : Type u} {H : Type v}
    [Group G] [Group H] {f : G →* H} :
    IsFrattiniEmbedding f ↔ Function.Injective f ∧ ∀ g k : G, IsConj g k ↔ IsConj (f g) (f k) :=
  Iff.rfl

/-- Every Frattini embedding is injective. -/
theorem IsFrattiniEmbedding.injective {G : Type u} {H : Type v} [Group G] [Group H]
    {f : G →* H} (hf : IsFrattiniEmbedding f) : Function.Injective f := hf.1

/-- A Frattini embedding reflects and preserves conjugacy. -/
theorem IsFrattiniEmbedding.isConj_iff {G : Type u} {H : Type v} [Group G] [Group H]
    {f : G →* H} (hf : IsFrattiniEmbedding f) {g k : G} : IsConj g k ↔ IsConj (f g) (f k) :=
  hf.2 g k

/-- Constructor for `Group.IsFrattiniEmbedding` from injectivity and conjugacy reflection. -/
theorem IsFrattiniEmbedding.mk' {G : Type u} {H : Type v} [Group G] [Group H]
    {f : G →* H} (hinj : Function.Injective f)
    (hrefl : ∀ ⦃g k : G⦄, IsConj (f g) (f k) → IsConj g k) : IsFrattiniEmbedding f :=
  ⟨hinj, fun _ _ ↦ ⟨f.map_isConj, fun h ↦ hrefl h⟩⟩

/-- The identity homomorphism is a Frattini embedding. -/
theorem IsFrattiniEmbedding.id (G : Type u) [Group G] : IsFrattiniEmbedding (MonoidHom.id G) :=
  ⟨Function.injective_id, fun _ _ ↦ Iff.rfl⟩

/-- Frattini embeddings are closed under composition. -/
theorem IsFrattiniEmbedding.comp {G : Type u} {H : Type v} {K : Type w}
    [Group G] [Group H] [Group K] {g : H →* K} {f : G →* H}
    (hg : IsFrattiniEmbedding g) (hf : IsFrattiniEmbedding f) : IsFrattiniEmbedding (g.comp f) :=
  ⟨hg.1.comp hf.1, fun x y ↦ (hf.2 x y).trans (hg.2 (f x) (f y))⟩

/-- **Frattini Embedding Inheritance**: if `f : G →* H` is a Frattini embedding, `[Group.FG G]`,
and `H` has solvable conjugacy problem, then `G` has solvable conjugacy problem. -/
theorem IsFrattiniEmbedding.hasSolvableConjugacyProblem {G : Type u} {H : Type v}
    [Group G] [Group H] [Group.FG G] {f : G →* H} (hf : IsFrattiniEmbedding f)
    (hH : HasSolvableConjugacyProblem H) : HasSolvableConjugacyProblem G := by
  obtain ⟨m, ⟨P⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp ‹Group.FG G›
  obtain ⟨_, _, hψ, hcomp⟩ := hH
  exact ⟨m, P.lift, P.lift_surjective,
    (FreeGroup.computablePred_prod_comp_of_surjective (f.comp P.lift) hψ (r := IsConj) hcomp).of_eq
      fun _ ↦ hf.isConj_iff.symm⟩

end Group
/-- Every multiplicative group isomorphism is a Frattini embedding. -/
theorem MulEquiv.isFrattiniEmbedding {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) : Group.IsFrattiniEmbedding e.toMonoidHom :=
  Group.IsFrattiniEmbedding.mk' e.injective fun _ _ h ↦ by
    simpa using e.symm.toMonoidHom.map_isConj h

/-- Solvability of the conjugacy problem is invariant under multiplicative isomorphism across
universes. -/
theorem MulEquiv.hasSolvableConjugacyProblem_iff {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) : Group.HasSolvableConjugacyProblem G ↔ Group.HasSolvableConjugacyProblem H :=
  ⟨fun ⟨n, φ, hφ, hcomp⟩ ↦ ⟨n, e.toMonoidHom.comp φ, e.surjective.comp hφ,
      hcomp.of_eq fun _ ↦ e.isFrattiniEmbedding.isConj_iff⟩,
   fun ⟨n, ψ, hψ, hcomp⟩ ↦ ⟨n, e.symm.toMonoidHom.comp ψ, e.symm.surjective.comp hψ,
      hcomp.of_eq fun _ ↦ e.symm.isFrattiniEmbedding.isConj_iff⟩⟩

/-! ### 5. Kuznetsov's Theorem and the Canonical Boone--Higman Conjecture -/

namespace Group
private def conjWordProd {α : Type*} (w : FreeGroup α) (L : List (FreeGroup α × Bool)) :
    FreeGroup α := (L.map fun p ↦ p.1 * (bif p.2 then w else w⁻¹) * p.1⁻¹).prod

private lemma computable₂_conjWordProd {α : Type*} [Primcodable α] :
    Computable₂ (conjWordProd : FreeGroup α → List (FreeGroup α × Bool) → FreeGroup α) := by
  have hmid : Computable fun r : (FreeGroup α × List (FreeGroup α × Bool)) ×
      (FreeGroup α × Bool) ↦ bif r.2.2 then r.1.1 else r.1.1⁻¹ :=
    Computable.cond (Primrec.snd.to_comp.comp Computable.snd)
      (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.fst).inv
  have hterm : Computable₂ fun (q : FreeGroup α × List (FreeGroup α × Bool))
      (p : FreeGroup α × Bool) ↦ p.1 * (bif p.2 then q.1 else q.1⁻¹) * p.1⁻¹ :=
    Computable.to₂ (((Primrec.fst.to_comp.comp Computable.snd).mul hmid).mul
      (Primrec.fst.to_comp.comp Computable.snd).inv)
  exact Computable₂.mk (Computable.list_prod (Computable.list_map Computable.snd hterm))

private lemma mem_normalClosure_singleton_iff_exists_conjWordProd {α H : Type*} [Group H]
    {π : FreeGroup α →* H} (hπ : Function.Surjective π) (w : FreeGroup α) (y : H) :
    y ∈ Subgroup.normalClosure {π w} ↔
      ∃ L : List (FreeGroup α × Bool), π (conjWordProd w L) = y := by
  constructor
  · intro hy
    let K : Subgroup H :=
      { carrier := {z : H | ∃ L : List (FreeGroup α × Bool), π (conjWordProd w L) = z}
        one_mem' := ⟨[], by simp [conjWordProd]⟩
        mul_mem' := by rintro _ _ ⟨L₁, rfl⟩ ⟨L₂, rfl⟩; exact ⟨L₁ ++ L₂, by simp [conjWordProd]⟩
        inv_mem' := by
          rintro _ ⟨L, rfl⟩; refine ⟨L.reverse.map (fun p ↦ (p.1, !p.2)), ?_⟩
          rw [← map_inv]; congr 1; induction L with
          | nil => simp [conjWordProd]
          | cons hd tl ih =>
            simp only [conjWordProd, List.reverse_cons, List.map_append, List.prod_append,
              List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev,
              inv_inv] at ih ⊢
            rw [ih]; cases hd.2 <;> simp [mul_assoc] }
    have : K.Normal := ⟨by
      rintro z ⟨L, rfl⟩ h; obtain ⟨k, rfl⟩ := hπ h; refine ⟨L.map (fun p ↦ (k * p.1, p.2)), ?_⟩
      rw [← map_inv, ← map_mul, ← map_mul]; congr 1; induction L with
      | nil => simp [conjWordProd]
      | cons hd tl ih =>
        simp only [conjWordProd, List.map_map, Function.comp_def, List.map_cons, List.prod_cons,
          mul_inv_rev] at ih ⊢
        rw [ih]; group⟩
    have hwK : {π w} ⊆ (K : Set H) := by rintro _ rfl; exact ⟨[(1, true)], by simp [conjWordProd]⟩
    exact Subgroup.normalClosure_le_normal hwK hy
  · rintro ⟨L, rfl⟩; induction L with
    | nil => simp [conjWordProd]
    | cons hd tl ih =>
      simp only [conjWordProd, List.map_cons, List.prod_cons, map_mul, map_inv]
      refine mul_mem ?_ ih
      have hbase : π (bif hd.2 then w else w⁻¹) ∈ Subgroup.normalClosure {π w} := by
        cases hd.2
        · simpa using inv_mem (Subgroup.subset_normalClosure (Set.mem_singleton (π w)))
        · exact Subgroup.subset_normalClosure (Set.mem_singleton (π w))
      simpa [mul_assoc] using Subgroup.normalClosure_normal.conj_mem _ hbase (π hd.1)

/-- **Kuznetsov's Theorem** (A. V. Kuznetsov, 1958): every finitely presented simple group has
solvable word problem. -/
theorem IsFinitelyPresented.hasSolvableWordProblem_of_isSimpleGroup {G : Type u} [Group G]
    [Group.IsFinitelyPresented G] [IsSimpleGroup G] : HasSolvableWordProblem G := by
  classical
  obtain ⟨n, S, hSfin, ⟨e⟩⟩ := Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup (G := G)
  have : Nontrivial (PresentedGroup S) :=
    let ⟨a, b, hab⟩ := exists_pair_ne G; ⟨⟨e a, e b, e.injective.ne hab⟩⟩
  have : IsSimpleGroup (PresentedGroup S) :=
    IsSimpleGroup.isSimpleGroup_of_surjective e.toMonoidHom e.surjective
  obtain ⟨y₀, hy₀⟩ := exists_ne (1 : PresentedGroup S)
  obtain ⟨w₀, hw₀⟩ := PresentedGroup.mk_surjective S y₀
  have hw₀_ne : PresentedGroup.mk S w₀ ≠ 1 := hw₀.symm ▸ hy₀
  have hiff_ne : ∀ w : FreeGroup (Fin n), PresentedGroup.mk S w ≠ 1 ↔
      ∃ L : List (FreeGroup (Fin n) × Bool),
        PresentedGroup.mk S (conjWordProd w L) = PresentedGroup.mk S w₀ := fun w ↦ by
    rw [← mem_normalClosure_singleton_iff_exists_conjWordProd (PresentedGroup.mk_surjective S)]
    refine ⟨fun hne ↦ ?_, fun hmem h1 ↦ ?_⟩
    · rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal
        (Subgroup.normalClosure {PresentedGroup.mk S w}) with hbot | htop
      · exact False.elim (hne (Subgroup.mem_bot.mp
          (hbot ▸ Subgroup.subset_normalClosure (Set.mem_singleton _))))
      · rw [htop]; trivial
    · rw [h1] at hmem
      exact hw₀_ne (Subgroup.mem_bot.mp (Subgroup.normalClosure_le_normal (by simp) hmem))
  have hpair : Computable fun p : FreeGroup (Fin n) × List (FreeGroup (Fin n) × Bool) ↦
      (conjWordProd p.1 p.2, w₀) :=
    (computable₂_conjWordProd.comp Computable.fst Computable.snd).pair (Computable.const w₀)
  have hre_ne : REPred fun w : FreeGroup (Fin n) ↦ PresentedGroup.mk S w ≠ 1 :=
    (PaperLib.REPred.exists_primcodable (PaperLib.REPred.preimage hpair
      (PresentedGroup.rePred_mk_eq_mk (PaperLib.REPred.finite hSfin)))).of_eq fun w ↦
      (hiff_ne w).symm
  have hsolvS : PresentedGroup.HasSolvableWordProblem S :=
    PresentedGroup.hasSolvableWordProblem_iff.mpr (ComputablePred.computable_iff_re_compl_re.mpr
      ⟨PresentedGroup.rePred_mk_eq_one_of_finite hSfin, hre_ne⟩)
  exact e.hasSolvableWordProblem_iff.mpr (hasSolvableWordProblem_presentedGroup_iff.mpr hsolvS)

/-- Every finitely generated group embedding into a finitely presented simple group has solvable
word problem (the unconditional converse direction of the Boone--Higman Conjecture). -/
theorem hasSolvableWordProblem_of_injective_isSimpleGroup {G : Type u} {H : Type v}
    [Group G] [Group H] [Group.FG G] [Group.IsFinitelyPresented H] [IsSimpleGroup H]
    {ι : G →* H} (hι : Function.Injective ι) : HasSolvableWordProblem G :=
  (IsFinitelyPresented.hasSolvableWordProblem_of_isSimpleGroup (G := H)).of_injective hι

/-- **Relativized Boone--Higman Conjecture** (`Group.BooneHigmanConjectureFor P`): for every
finitely generated group `G` satisfying `P G`, `G` has solvable word problem iff `G` embeds into a
finitely presented simple group (W. W. Boone and G. Higman, *J. Austral. Math. Soc.* 18 (1974),
41--53; J. Belk, C. Bleak, F. Matucci, and M. C. B. Zaremsky (2023)). -/
def BooneHigmanConjectureFor (P : ∀ G : Type u, [Group G] → Prop) : Prop :=
  ∀ (G : Type u) [Group G], P G → Group.FG G → (Group.HasSolvableWordProblem G ↔
    ∃ (H : Type u) (_ : Group H) (_ : Group.IsFinitelyPresented H) (_ : IsSimpleGroup H)
      (ι : G →* H), Function.Injective ι)

theorem booneHigmanConjectureFor_def (P : ∀ G : Type u, [Group G] → Prop) :
    BooneHigmanConjectureFor P = ∀ (G : Type u) [Group G], P G → Group.FG G →
      (Group.HasSolvableWordProblem G ↔ ∃ (H : Type u) (_ : Group H)
        (_ : Group.IsFinitelyPresented H) (_ : IsSimpleGroup H) (ι : G →* H),
        Function.Injective ι) := (rfl)

@[simp, grind =] theorem booneHigmanConjectureFor_iff {P : ∀ G : Type u, [Group G] → Prop} :
    BooneHigmanConjectureFor P ↔ ∀ (G : Type u) [Group G], P G → Group.FG G →
      (Group.HasSolvableWordProblem G ↔ ∃ (H : Type u) (_ : Group H)
        (_ : Group.IsFinitelyPresented H) (_ : IsSimpleGroup H) (ι : G →* H),
        Function.Injective ι) := Iff.rfl

/-- By Kuznetsov's theorem and subgroup inheritance, `Group.BooneHigmanConjectureFor P` is
equivalent to its forward embedding implication alone. -/
theorem booneHigmanConjectureFor_iff_imp {P : ∀ G : Type u, [Group G] → Prop} :
    BooneHigmanConjectureFor P ↔ ∀ (G : Type u) [Group G], P G → Group.FG G →
      HasSolvableWordProblem G → ∃ (H : Type u) (_ : Group H) (_ : Group.IsFinitelyPresented H)
        (_ : IsSimpleGroup H) (ι : G →* H), Function.Injective ι :=
  ⟨fun h G _ hP hFG hWP ↦ (h G hP hFG).mp hWP,
   fun h G _ hP hFG ↦ ⟨h G hP hFG, fun ⟨_, _, _, _, _, hι⟩ ↦ by
     have := hFG; exact hasSolvableWordProblem_of_injective_isSimpleGroup hι⟩⟩

/-- Antitone monotonicity of `Group.BooneHigmanConjectureFor` in the class predicate `P`. -/
theorem BooneHigmanConjectureFor.mono {P Q : ∀ G : Type u, [Group G] → Prop}
    (hPQ : ∀ (G : Type u) [Group G], P G → Q G) (hQ : BooneHigmanConjectureFor Q) :
    BooneHigmanConjectureFor P := fun G _ hP hFG ↦ hQ G (hPQ G hP) hFG

/-- Conditional forward elimination of `Group.BooneHigmanConjectureFor`. -/
theorem BooneHigmanConjectureFor.exists_fp_simple_embedding {P : ∀ G : Type u, [Group G] → Prop}
    (h : BooneHigmanConjectureFor P) {G : Type u} [Group G] (hP : P G)
    (hWP : HasSolvableWordProblem G) : ∃ (H : Type u) (_ : Group H)
      (_ : Group.IsFinitelyPresented H) (_ : IsSimpleGroup H) (ι : G →* H), Function.Injective ι :=
  (h G hP hWP.fg).mp hWP

/-- **The Boone--Higman Conjecture** (W. W. Boone and G. Higman, *J. Austral. Math. Soc.* 18
(1974), 41--53; see also J. Belk, C. Bleak, F. Matucci, and M. C. B. Zaremsky (2023)): a finitely
generated group has solvable word problem iff it embeds into a finitely presented simple group. -/
def BooneHigmanConjecture : Prop := BooneHigmanConjectureFor.{u} (fun _ _ ↦ True)

theorem booneHigmanConjecture_def :
    BooneHigmanConjecture.{u} = BooneHigmanConjectureFor.{u} (fun _ _ ↦ True) := (rfl)

@[simp, grind =] theorem booneHigmanConjecture_iff :
    BooneHigmanConjecture.{u} ↔ ∀ (G : Type u) [Group G], Group.FG G →
      (Group.HasSolvableWordProblem G ↔ ∃ (H : Type u) (_ : Group H)
        (_ : Group.IsFinitelyPresented H) (_ : IsSimpleGroup H) (ι : G →* H),
        Function.Injective ι) := ⟨fun h G _ hFG ↦ h G trivial hFG, fun h G _ _ hFG ↦ h G hFG⟩

/-- `Group.BooneHigmanConjecture` is equivalent to its forward implication alone. -/
theorem booneHigmanConjecture_iff_imp :
    BooneHigmanConjecture.{u} ↔ ∀ (G : Type u) [Group G], Group.FG G → HasSolvableWordProblem G →
      ∃ (H : Type u) (_ : Group H) (_ : Group.IsFinitelyPresented H) (_ : IsSimpleGroup H)
        (ι : G →* H), Function.Injective ι := by
  rw [booneHigmanConjecture_def, booneHigmanConjectureFor_iff_imp]
  exact ⟨fun h G _ hFG hWP ↦ h G trivial hFG hWP, fun h G _ _ hFG hWP ↦ h G hFG hWP⟩

/-- `Group.BooneHigmanConjecture` implies `Group.BooneHigmanConjectureFor P` for every `P`. -/
theorem BooneHigmanConjecture.booneHigmanConjectureFor (h : BooneHigmanConjecture.{u})
    (P : ∀ G : Type u, [Group G] → Prop) : BooneHigmanConjectureFor P := h.mono fun _ _ _ ↦ trivial

/-- Conditional forward elimination of `Group.BooneHigmanConjecture`. -/
theorem BooneHigmanConjecture.exists_fp_simple_embedding (h : BooneHigmanConjecture.{u})
    {G : Type u} [Group G] (hWP : HasSolvableWordProblem G) : ∃ (H : Type u) (_ : Group H)
      (_ : Group.IsFinitelyPresented H) (_ : IsSimpleGroup H) (ι : G →* H), Function.Injective ι :=
  (h.booneHigmanConjectureFor (fun _ _ ↦ True)).exists_fp_simple_embedding trivial hWP

private lemma booneHigmanConjecture_transfer (ha : BooneHigmanConjecture.{u}) :
    BooneHigmanConjecture.{v} := by
  refine booneHigmanConjecture_iff_imp.mpr fun G _ _ hWP ↦ ?_
  obtain ⟨n, φ, hφ, -⟩ := id hWP
  have hnc : Subgroup.normalClosure (φ.ker : Set (FreeGroup (Fin n))) = φ.ker :=
    Subgroup.normalClosure_eq_self φ.ker
  let eGᵤ : G ≃* ULift.{u} (PresentedGroup (φ.ker : Set (FreeGroup (Fin n)))) :=
    ((QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm.trans
      (QuotientGroup.quotientMulEquivOfEq hnc.symm)).trans MulEquiv.ulift.symm
  obtain ⟨Hᵤ, _, _, _, ιᵤ, hιᵤ⟩ :=
    ha.exists_fp_simple_embedding (eGᵤ.hasSolvableWordProblem_iff.mp hWP)
  obtain ⟨_, R, hRfin, ⟨eH₀⟩⟩ := Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup (G := Hᵤ)
  have : Finite R := hRfin.to_subtype
  let Hᵥ : Type v := ULift.{v} (PresentedGroup R)
  let eHᵥ : Hᵤ ≃* Hᵥ := eH₀.trans MulEquiv.ulift.symm
  have : Group.IsFinitelyPresented Hᵥ := Group.IsFinitelyPresented.equiv eHᵥ
  have : Nontrivial Hᵥ :=
    let ⟨a, b, hab⟩ := exists_pair_ne Hᵤ; ⟨⟨eHᵥ a, eHᵥ b, eHᵥ.injective.ne hab⟩⟩
  have : IsSimpleGroup Hᵥ :=
    IsSimpleGroup.isSimpleGroup_of_surjective eHᵥ.toMonoidHom eHᵥ.surjective
  exact ⟨Hᵥ, inferInstance, inferInstance, inferInstance,
    eHᵥ.toMonoidHom.comp (ιᵤ.comp eGᵤ.toMonoidHom),
    eHᵥ.injective.comp (hιᵤ.comp eGᵤ.injective)⟩

/-- Universe invariance of `Group.BooneHigmanConjecture`: the conjecture holds in `Type u` iff it
holds in `Type v`. -/
theorem booneHigmanConjecture_iff_univ : BooneHigmanConjecture.{u} ↔ BooneHigmanConjecture.{v} :=
  ⟨booneHigmanConjecture_transfer, booneHigmanConjecture_transfer⟩

/-! ### 6. Witnesses and Hypothesis-Sharpness Benchmarks -/

/-- The infinite cyclic group `Multiplicative ℤ` has solvable word problem. -/
theorem hasSolvableWordProblem_multiplicative_int : HasSolvableWordProblem (Multiplicative ℤ) :=
  (FreeGroup.mulEquivIntOfUnique (α := Fin 1)).hasSolvableWordProblem_iff.mp
    hasSolvableWordProblem_of_isComputableGroup

/-- The infinite cyclic group `Multiplicative ℤ` has solvable conjugacy problem. -/
theorem hasSolvableConjugacyProblem_multiplicative_int :
    HasSolvableConjugacyProblem (Multiplicative ℤ) :=
  hasSolvableConjugacyProblem_iff_hasSolvableWordProblem.mpr
    hasSolvableWordProblem_multiplicative_int

/-- Joint non-vacuity witness: `Multiplicative ℤ` is nontrivial and infinite, and has both solvable
word problem and solvable conjugacy problem. -/
theorem nontrivial_and_hasSolvableConjugacyProblem_multiplicative_int :
    Nontrivial (Multiplicative ℤ) ∧ Infinite (Multiplicative ℤ) ∧
      HasSolvableWordProblem (Multiplicative ℤ) ∧ HasSolvableConjugacyProblem (Multiplicative ℤ) :=
  ⟨inferInstance, inferInstance, hasSolvableWordProblem_multiplicative_int,
    hasSolvableConjugacyProblem_multiplicative_int⟩

/-- Sharpness of `[Group.FG G]` in `Group.hasSolvableWordProblem_of_isComputableGroup`: `FreeGroup
ℕ` is a `Primcodable` computable group yet does not satisfy `Group.HasSolvableWordProblem`. -/
theorem not_hasSolvableWordProblem_freeGroup_nat : ¬ HasSolvableWordProblem (FreeGroup ℕ) := by
  intro ⟨n, φ, hφ, _⟩
  let boundOf : FreeGroup ℕ → ℕ := fun w ↦ (w.toWord.map Prod.fst).foldr max 0
  let M : ℕ := (Finset.univ : Finset (Fin n)).sup (fun i ↦ boundOf (φ (FreeGroup.of i))) + 1
  let projM : FreeGroup ℕ →* Multiplicative ℤ :=
    FreeGroup.lift fun k : ℕ ↦ if k = M then Multiplicative.ofAdd (1 : ℤ) else 1
  have hle : ∀ L : List ℕ, ∀ x ∈ L, x ≤ L.foldr max 0 := fun L ↦ by
    induction L with
    | nil => simp
    | cons a tl ih =>
      intro x hx; rcases List.mem_cons.mp hx with rfl | htl
      · exact le_max_left _ _
      · exact (ih x htl).trans (le_max_right _ _)
  have hvanish : ∀ i : Fin n, projM (φ (FreeGroup.of i)) = 1 := fun i ↦ by
    have hlt : boundOf (φ (FreeGroup.of i)) < M := Nat.lt_succ_of_le
      (Finset.le_sup (f := fun j ↦ boundOf (φ (FreeGroup.of j))) (Finset.mem_univ i))
    have hnotMem : ∀ p ∈ (φ (FreeGroup.of i)).toWord, p.1 ≠ M := by
      rintro ⟨k, b⟩ hp (rfl : k = M)
      exact Nat.lt_irrefl M ((hle _ M (List.mem_map_of_mem (f := Prod.fst) hp)).trans_lt hlt)
    conv_lhs => rw [← FreeGroup.mk_toWord (x := φ (FreeGroup.of i))]
    rw [FreeGroup.lift_mk]
    have hones : ((φ (FreeGroup.of i)).toWord.map fun p : ℕ × Bool ↦
        cond p.2 (if p.1 = M then Multiplicative.ofAdd (1 : ℤ) else 1)
          (if p.1 = M then Multiplicative.ofAdd (1 : ℤ) else 1)⁻¹) =
        (φ (FreeGroup.of i)).toWord.map (fun _ ↦ (1 : Multiplicative ℤ)) :=
      List.map_congr_left fun p hp ↦ by have hne := hnotMem p hp; cases p.2 <;> simp [hne]
    rw [hones, List.prod_map_one]
  have hcomp_one : projM.comp φ = 1 := by ext i; exact hvanish i
  obtain ⟨w, hw⟩ := hφ (FreeGroup.of M)
  have h1 : projM (FreeGroup.of M) = 1 := hw ▸ DFunLike.congr_fun hcomp_one w
  have h2 : projM (FreeGroup.of M) = Multiplicative.ofAdd (1 : ℤ) := by simp [projM]
  exact absurd (Multiplicative.ofAdd.injective (h2.symm.trans h1)) one_ne_zero

/-- Negative benchmark for `Group.IsFrattiniEmbedding`: there exists an injective homomorphism
`f : G →* H` on a nontrivial group `G` that is not a Frattini embedding (`⟨(0 1 2)⟩ ↪ S_3`). -/
theorem exists_injective_not_isFrattiniEmbedding :
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (_ : Nontrivial G) (f : G →* H),
      Function.Injective f ∧ ¬ IsFrattiniEmbedding f := by
  let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let K : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers c
  let x : K := ⟨c, Subgroup.mem_zpowers c⟩
  have hx_ne : x ≠ 1 := fun h ↦ by
    have hc : c 0 = 0 := congrArg (fun g : Equiv.Perm (Fin 3) ↦ g 0) (congrArg Subtype.val h)
    revert hc; decide
  have hx_ne_inv : x ≠ x⁻¹ := fun h ↦ by
    have hc : c 0 = c⁻¹ 0 := congrArg (fun g : Equiv.Perm (Fin 3) ↦ g 0) (congrArg Subtype.val h)
    revert hc; decide
  have hnot_conj_K : ¬ IsConj x x⁻¹ := fun hconj ↦ by
    obtain ⟨u, hu⟩ := isConj_iff.mp hconj
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp u.property
    refine hx_ne_inv (Subtype.ext (by
      change c = u.val * c * u.val⁻¹
      rw [← hm, ((Commute.refl c).zpow_left m).eq, mul_assoc, mul_inv_cancel, mul_one]) |>.trans hu)
  have hconj_S3 : IsConj (K.subtype x) (K.subtype x⁻¹) :=
    isConj_iff.mpr ⟨Equiv.swap 1 2, by change Equiv.swap 1 2 * c * (Equiv.swap 1 2)⁻¹ = c⁻¹; decide⟩
  exact ⟨K, Equiv.Perm (Fin 3), inferInstance, inferInstance, ⟨⟨x, 1, hx_ne⟩⟩, K.subtype,
    K.subtype_injective, fun hf ↦ hnot_conj_K (hf.isConj_iff.mpr hconj_S3)⟩

end Group

end
