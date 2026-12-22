module

public import PaperLib.Computability.EffectiveAlgebra.Conjugacy
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

import PaperLib.Computability.EffectiveAlgebra.Basic
import PaperLib.GroupTheory.Presentation.FinitelyPresented.Basic
import TauCeti.Computability.RE

/-!
# Decidable Membership and Computable Word Lifting in Finitely Generated Groups

This module develops generating-set-invariant decidable subset membership (`Group.HasDecidableMem`)
for finitely generated groups, together with computable word-lifting and factorization primitives
needed for effective Britton reduction, effective amalgamated-product normal forms, and strongly
benign subgroups:

1. **`Group.HasDecidableMem`**: a subset `S : Set G` of a group `G` has decidable membership if
   there exists a surjective homomorphism `φ : FreeGroup (Fin n) →* G` such that
   `ComputablePred (fun w ↦ φ w ∈ S)`. By `FreeGroup.computablePred_comp_iff_of_surjective`, this
   is independent of the choice of finite generating surjection
   (`Group.hasDecidableMem_iff_of_surjective`), generalizes `Group.HasSolvableWordProblem`
   (`Group.hasDecidableMem_singleton_one_iff`), and is closed under Boolean operations,
   preimages along group homomorphisms, left/right translates, inversion, subgroup-product
   commutation (`(A : Set G) * (B : Set G)` iff `(B : Set G) * (A : Set G)`), group isomorphisms,
   and direct products.
2. **Computable Word Lifting and Factorization**:
   - `Group.exists_computable_lift_of_fg`: for any finitely generated subgroup `A ≤ G₁` with
     decidable membership in a finitely generated group `G₁` with solvable word problem, and any
     homomorphism `ψ : A →* G₂` into a finitely generated group `G₂`, there is a total computable
     word map lifting `ψ` on `φ₁⁻¹(A)`.
   - `Group.exists_computable_factor_mul_fg`: whenever `S : Set G` and `S * (H : Set G)` have
     decidable membership with `H : Subgroup G` finitely generated, there is a total computable
     factorizer extracting `h ∈ H` with `g * h⁻¹ ∈ S` on every `g ∈ S * H`.

## Main declarations

* `Group.HasDecidableMem`, `Group.hasDecidableMem_def`, `Group.hasDecidableMem_iff`,
  `Group.HasDecidableMem.fg`, `Group.hasDecidableMem_iff_of_surjective`,
  `Group.hasDecidableMem_singleton_one_iff`.
* `Group.HasDecidableMem.compl`, `Group.HasDecidableMem.inter`, `Group.HasDecidableMem.union`,
  `Group.HasDecidableMem.preimage`, `Group.HasDecidableMem.of_mulEquiv`,
  `Group.HasDecidableMem.inv_set`, `Group.hasDecidableMem_mul_subgroup_comm`,
  `Group.HasDecidableMem.prod_set`.
* `Group.exists_computable_lift_of_fg`, `Group.exists_computable_factor_mul_fg`,
  `Group.hasDecidableMem_freeGroup_fin_iff`.
-/

public section

open scoped Pointwise

universe u v

namespace PaperLib.Group

open _root_.Group

section Basic

/-- A subset `S : Set G` of a group `G` has **decidable membership** (`HasDecidableMem S`) if
there exists a finite generating surjection `φ : FreeGroup (Fin n) →* G` whose preimage
`{w : FreeGroup (Fin n) | φ w ∈ S}` is a computable predicate. -/
@[expose] def HasDecidableMem {G : Type u} [Group G] (S : Set G) : Prop :=
  ∃ (n : ℕ) (φ : FreeGroup (Fin n) →* G),
    Function.Surjective φ ∧ ComputablePred fun w : FreeGroup (Fin n) ↦ φ w ∈ S

/-- Definitional unfolding of `Group.HasDecidableMem`. -/
theorem hasDecidableMem_def {G : Type u} [Group G] (S : Set G) :
    HasDecidableMem S = ∃ (n : ℕ) (φ : FreeGroup (Fin n) →* G),
      Function.Surjective φ ∧ ComputablePred fun w : FreeGroup (Fin n) ↦ φ w ∈ S := rfl

/-- Characterization of `Group.HasDecidableMem`. -/
theorem hasDecidableMem_iff {G : Type u} [Group G] {S : Set G} :
    HasDecidableMem S ↔ ∃ (n : ℕ) (φ : FreeGroup (Fin n) →* G),
      Function.Surjective φ ∧ ComputablePred fun w : FreeGroup (Fin n) ↦ φ w ∈ S := Iff.rfl

/-- Any group admitting a subset with decidable membership is finitely generated. -/
theorem HasDecidableMem.fg {G : Type u} [Group G] {S : Set G} (hS : HasDecidableMem S) :
    Group.FG G := by
  obtain ⟨n, φ, hφ, _⟩ := hS
  exact Group.fg_of_surjective hφ

/-- Generating-set invariance of `Group.HasDecidableMem`: for any finite `Primcodable` alphabet
`α` and any surjective homomorphism `φ : FreeGroup α →* G`, `HasDecidableMem S` holds if and only
if `fun w ↦ φ w ∈ S` is computable on `FreeGroup α`. -/
theorem hasDecidableMem_iff_of_surjective {G α : Type*} [Group G] [Finite α] [Primcodable α]
    {φ : FreeGroup α →* G} (hφ : Function.Surjective φ) {S : Set G} :
    HasDecidableMem S ↔ ComputablePred fun w : FreeGroup α ↦ φ w ∈ S := by
  constructor
  · rintro ⟨n, ψ, hψ, hcomp⟩
    exact (FreeGroup.computablePred_comp_iff_of_surjective hφ hψ (· ∈ S)).mpr hcomp
  · intro hcomp
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
    let ψ : FreeGroup (Fin n) →* G := φ.comp (FreeGroup.freeGroupCongr e.symm).toMonoidHom
    have hψ : Function.Surjective ψ := hφ.comp (FreeGroup.freeGroupCongr e.symm).surjective
    exact ⟨n, ψ, hψ, (FreeGroup.computablePred_comp_iff_of_surjective hψ hφ (· ∈ S)).mpr hcomp⟩

/-- Decidable membership in the singleton `{1}` is equivalent to `Group.HasSolvableWordProblem G`.
-/
@[simp]
theorem hasDecidableMem_singleton_one_iff {G : Type u} [Group G] :
    HasDecidableMem ({1} : Set G) ↔ HasSolvableWordProblem G := by
  simp only [hasDecidableMem_iff, hasSolvableWordProblem_iff, Set.mem_singleton_iff]

/-- Every finitely generated group has decidable membership in `Set.univ`. -/
theorem hasDecidableMem_univ {G : Type u} [Group G] [Group.FG G] :
    HasDecidableMem (Set.univ : Set G) := by
  obtain ⟨n, ⟨P⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp ‹Group.FG G›
  refine ⟨n, P.lift, P.lift_surjective, ?_⟩
  exact (Computable.computablePred (p := fun _ : FreeGroup (Fin n) ↦ True)
    (Computable.const true)).of_eq fun _ ↦ by simp

/-- Every finitely generated group has decidable membership in `∅`. -/
theorem hasDecidableMem_empty {G : Type u} [Group G] [Group.FG G] :
    HasDecidableMem (∅ : Set G) := by
  obtain ⟨n, ⟨P⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp ‹Group.FG G›
  refine ⟨n, P.lift, P.lift_surjective, ?_⟩
  exact (Computable.computablePred (p := fun _ : FreeGroup (Fin n) ↦ False)
    (Computable.const false)).of_eq fun _ ↦ by simp

/-- Complement of a decidable subset is decidable. -/
theorem HasDecidableMem.compl {G : Type u} [Group G] {S : Set G} (hS : HasDecidableMem S) :
    HasDecidableMem Sᶜ := by
  obtain ⟨n, φ, hφ, hc⟩ := hS
  exact ⟨n, φ, hφ, hc.not⟩

/-- Intersection of two decidable subsets is decidable. -/
theorem HasDecidableMem.inter {G : Type u} [Group G] {S T : Set G}
    (hS : HasDecidableMem S) (hT : HasDecidableMem T) : HasDecidableMem (S ∩ T) := by
  obtain ⟨n, φ, hφ, hcS⟩ := hS
  have hcT := (hasDecidableMem_iff_of_surjective hφ).mp hT
  exact ⟨n, φ, hφ, hcS.and hcT⟩

/-- Union of two decidable subsets is decidable. -/
theorem HasDecidableMem.union {G : Type u} [Group G] {S T : Set G}
    (hS : HasDecidableMem S) (hT : HasDecidableMem T) : HasDecidableMem (S ∪ T) := by
  have h := (hS.compl.inter hT.compl).compl
  simpa [Set.compl_inter] using h

/-- Preimage of a decidable subset under any homomorphism from a finitely generated group is
decidable. -/
theorem HasDecidableMem.preimage {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂] [Group.FG G₁]
    (f : G₁ →* G₂) {S : Set G₂} (hS : HasDecidableMem S) : HasDecidableMem (f ⁻¹' S) := by
  obtain ⟨n₁, ⟨P₁⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp ‹Group.FG G₁›
  obtain ⟨n₂, φ₂, hφ₂, hc₂⟩ := hS
  exact (hasDecidableMem_iff_of_surjective P₁.lift_surjective).mpr
    (FreeGroup.computablePred_comp_of_surjective (f.comp P₁.lift) hφ₂ hc₂)

/-- Decidable membership transfers across group isomorphisms. -/
theorem HasDecidableMem.of_mulEquiv {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) {S : Set G₁} (hS : HasDecidableMem S) : HasDecidableMem (e '' S) := by
  have : Group.FG G₁ := hS.fg
  have : Group.FG G₂ := Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
  have hEq : e '' S = e.symm ⁻¹' S := by
    ext y; exact ⟨fun ⟨x, hx, h⟩ ↦ by simpa [← h] using hx,
      fun h ↦ ⟨e.symm y, h, e.apply_symm_apply y⟩⟩
  rw [hEq]
  exact hS.preimage e.symm.toMonoidHom

/-- Left translation preserves decidable membership. -/
theorem HasDecidableMem.mul_left_preimage {G : Type u} [Group G] {S : Set G}
    (hS : HasDecidableMem S) (g : G) : HasDecidableMem ((g * ·) ⁻¹' S) := by
  obtain ⟨n, φ, hφ, hc⟩ := hS
  obtain ⟨w₀, rfl⟩ := hφ g
  refine ⟨n, φ, hφ, ?_⟩
  have hmul : Computable fun w : FreeGroup (Fin n) ↦ w₀ * w :=
    (Computable.const w₀).mul Computable.id
  exact (ComputablePred.computable_of_manyOneReducible ⟨_, hmul, fun w ↦ by
    simp [map_mul]⟩ hc)

/-- Right translation preserves decidable membership. -/
theorem HasDecidableMem.mul_right_preimage {G : Type u} [Group G] {S : Set G}
    (hS : HasDecidableMem S) (g : G) : HasDecidableMem ((· * g) ⁻¹' S) := by
  obtain ⟨n, φ, hφ, hc⟩ := hS
  obtain ⟨w₀, rfl⟩ := hφ g
  refine ⟨n, φ, hφ, ?_⟩
  have hmul : Computable fun w : FreeGroup (Fin n) ↦ w * w₀ :=
    Computable.id.mul (Computable.const w₀)
  exact (ComputablePred.computable_of_manyOneReducible ⟨_, hmul, fun w ↦ by
    simp [map_mul]⟩ hc)

/-- Pointwise inversion preserves decidable membership. -/
theorem HasDecidableMem.inv_set {G : Type u} [Group G] {S : Set G}
    (hS : HasDecidableMem S) : HasDecidableMem (S⁻¹) := by
  obtain ⟨n, φ, hφ, hc⟩ := hS
  refine ⟨n, φ, hφ, ?_⟩
  exact ComputablePred.computable_of_manyOneReducible
    ⟨Inv.inv, Computable.id.inv, fun w ↦ by simp [Set.mem_inv, map_inv]⟩ hc

/-- For any two subgroups `A, B ≤ G`, the pointwise product `(A : Set G) * (B : Set G)` has
decidable membership if and only if `(B : Set G) * (A : Set G)` has decidable membership. -/
theorem hasDecidableMem_mul_subgroup_comm {G : Type u} [Group G] (A B : Subgroup G) :
    HasDecidableMem ((A : Set G) * (B : Set G)) ↔ HasDecidableMem ((B : Set G) * (A : Set G)) := by
  have hinv : ∀ (X Y : Subgroup G), ((X : Set G) * (Y : Set G))⁻¹ = (Y : Set G) * (X : Set G) := by
    intro X Y; ext g; simp only [Set.mem_inv, Set.mem_mul, SetLike.mem_coe]
    constructor
    · rintro ⟨x, hx, y, hy, hxy⟩
      refine ⟨y⁻¹, Y.inv_mem hy, x⁻¹, X.inv_mem hx, ?_⟩
      calc y⁻¹ * x⁻¹ = (x * y)⁻¹ := (mul_inv_rev x y).symm
        _ = g := by rw [hxy, inv_inv]
    · rintro ⟨y, hy, x, hx, hyx⟩
      refine ⟨x⁻¹, X.inv_mem hx, y⁻¹, Y.inv_mem hy, ?_⟩
      calc x⁻¹ * y⁻¹ = (y * x)⁻¹ := (mul_inv_rev y x).symm
        _ = g⁻¹ := by rw [hyx]
  exact ⟨fun h ↦ hinv A B ▸ h.inv_set, fun h ↦ hinv B A ▸ h.inv_set⟩

/-- Product of two decidable subsets in a direct product of groups is decidable. -/
theorem HasDecidableMem.prod_set {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    {S₁ : Set G₁} {S₂ : Set G₂} (h₁ : HasDecidableMem S₁) (h₂ : HasDecidableMem S₂) :
    HasDecidableMem (S₁ ×ˢ S₂) := by
  have : Group.FG G₁ := h₁.fg
  have : Group.FG G₂ := h₂.fg
  have : Group.FG (G₁ × G₂) := inferInstance
  have hEq : S₁ ×ˢ S₂ = (MonoidHom.fst G₁ G₂ ⁻¹' S₁) ∩ (MonoidHom.snd G₁ G₂ ⁻¹' S₂) := rfl
  rw [hEq]
  exact (h₁.preimage (MonoidHom.fst G₁ G₂)).inter (h₂.preimage (MonoidHom.snd G₁ G₂))

/-- Conjugate of a decidable subset is decidable. -/
theorem HasDecidableMem.conj_image {G : Type u} [Group G] {S : Set G}
    (hS : HasDecidableMem S) (g : G) :
    HasDecidableMem ((MulAut.conj g) '' S) :=
  hS.of_mulEquiv (MulAut.conj g)

end Basic

section ComputableLifts

/-- **Computable word lifting on a finitely generated decidable subgroup**: if `G₁, G₂` are
finitely generated (`φ₁, φ₂` surjective), `G₁` has solvable word problem, `A ≤ G₁` is finitely
generated with decidable membership, and `ψ : A →* G₂` is any homomorphism, then there exists a
total computable function `f : FreeGroup (Fin n₁) → FreeGroup (Fin n₂)` such that
`φ₂ (f w) = ψ ⟨φ₁ w, h⟩` whenever `φ₁ w ∈ A`. -/
theorem exists_computable_lift_of_fg {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    {n₁ n₂ : ℕ} {φ₁ : FreeGroup (Fin n₁) →* G₁} {φ₂ : FreeGroup (Fin n₂) →* G₂}
    (hφ₁ : Function.Surjective φ₁) (hφ₂ : Function.Surjective φ₂)
    (hWP₁ : HasSolvableWordProblem G₁) {A : Subgroup G₁} [Group.FG A]
    (hA : HasDecidableMem (A : Set G₁)) (ψ : A →* G₂) :
    ∃ f : FreeGroup (Fin n₁) → FreeGroup (Fin n₂),
      Computable f ∧ ∀ (w : FreeGroup (Fin n₁)) (h : φ₁ w ∈ A), φ₂ (f w) = ψ ⟨φ₁ w, h⟩ := by
  classical
  obtain ⟨k, ⟨PA⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp ‹Group.FG A›
  have hPA_surj : Function.Surjective PA.lift := PA.lift_surjective
  choose g₁ hg₁ using fun i : Fin k ↦ hφ₁ (PA.lift (FreeGroup.of i) : G₁)
  choose g₂ hg₂ using fun i : Fin k ↦ hφ₂ (ψ (PA.lift (FreeGroup.of i)))
  let lift₁ : FreeGroup (Fin k) →* FreeGroup (Fin n₁) := FreeGroup.lift g₁
  let lift₂ : FreeGroup (Fin k) →* FreeGroup (Fin n₂) := FreeGroup.lift g₂
  have hlift₁_comp : Computable lift₁ := FreeGroup.computable_lift (Primrec.dom_finite g₁).to_comp
  have hlift₂_comp : Computable lift₂ := FreeGroup.computable_lift (Primrec.dom_finite g₂).to_comp
  have hcomm₁ : ∀ u : FreeGroup (Fin k), φ₁ (lift₁ u) = (PA.lift u : G₁) := fun u ↦ by
    have : φ₁.comp lift₁ = A.subtype.comp PA.lift := by
      ext i; simp [lift₁, hg₁]
    exact DFunLike.congr_fun this u
  have hcomm₂ : ∀ u : FreeGroup (Fin k), φ₂ (lift₂ u) = ψ (PA.lift u) := fun u ↦ by
    have : φ₂.comp lift₂ = ψ.comp PA.lift := by
      ext i; simp [lift₂, hg₂]
    exact DFunLike.congr_fun this u
  have hA_comp : ComputablePred fun w : FreeGroup (Fin n₁) ↦ φ₁ w ∈ A :=
    (hasDecidableMem_iff_of_surjective hφ₁).mp hA
  have hEq_comp : ComputablePred fun p : FreeGroup (Fin n₁) × FreeGroup (Fin n₁) ↦
      φ₁ p.1 = φ₁ p.2 :=
    (hasSolvableWordProblem_iff_computablePred_eq_of_surjective hφ₁).mp hWP₁
  let P : FreeGroup (Fin n₁) → ℕ → Prop := fun w m ↦
    φ₁ w ∉ A ∨ ∃ u : FreeGroup (Fin k), Encodable.decode m = some u ∧ φ₁ (lift₁ u) = φ₁ w
  have hP_ex : ∀ w : FreeGroup (Fin n₁), ∃ m : ℕ, P w m := fun w ↦ by
    by_cases hw : φ₁ w ∈ A
    · obtain ⟨u, hu⟩ := hPA_surj ⟨φ₁ w, hw⟩
      refine ⟨Encodable.encode u, Or.inr ⟨u, Encodable.encodek u, ?_⟩⟩
      rw [hcomm₁ u, hu]
    · exact ⟨0, Or.inl hw⟩
  have hP_comp : ComputablePred fun p : FreeGroup (Fin n₁) × ℕ ↦ P p.1 p.2 := by
    have h1 : ComputablePred fun p : FreeGroup (Fin n₁) × ℕ ↦ φ₁ p.1 ∉ A :=
      ComputablePred.computable_of_manyOneReducible ⟨Prod.fst, Computable.fst, fun _ ↦ Iff.rfl⟩
        hA_comp.not
    have hdec : Computable fun p : FreeGroup (Fin n₁) × ℕ ↦
        (Encodable.decode (α := FreeGroup (Fin k)) p.2) :=
      Primrec.decode.to_comp.comp Computable.snd
    have hmatch : ComputablePred fun q : (FreeGroup (Fin n₁) × ℕ) × FreeGroup (Fin k) ↦
        φ₁ (lift₁ q.2) = φ₁ q.1.1 :=
      ComputablePred.computable_of_manyOneReducible
        ⟨fun q ↦ (lift₁ q.2, q.1.1),
          (hlift₁_comp.comp Computable.snd).pair (Computable.fst.comp Computable.fst),
          fun _ ↦ Iff.rfl⟩ hEq_comp
    have h2 : ComputablePred fun p : FreeGroup (Fin n₁) × ℕ ↦
        ∃ u : FreeGroup (Fin k), Encodable.decode p.2 = some u ∧ φ₁ (lift₁ u) = φ₁ p.1 :=
      ComputablePred.exists_eq_some_and hdec hmatch
    have hunion := (h1.not.and h2.not).not
    exact hunion.of_eq fun p ↦ by
      dsimp only [P]
      by_cases h : φ₁ p.1 ∈ A <;> simp [h]
  have hfind_comp : Computable fun w : FreeGroup (Fin n₁) ↦ Nat.find (hP_ex w) :=
    Computable.find hP_comp hP_ex
  let f : FreeGroup (Fin n₁) → FreeGroup (Fin n₂) := fun w ↦
    match Encodable.decode (α := FreeGroup (Fin k)) (Nat.find (hP_ex w)) with
    | some u => lift₂ u
    | none => 1
  have hf_comp : Computable f := by
    have hopt : Computable fun w : FreeGroup (Fin n₁) ↦
        (Encodable.decode (α := FreeGroup (Fin k)) (Nat.find (hP_ex w))).map lift₂ :=
      Computable.option_map (Primrec.decode.to_comp.comp hfind_comp)
        (hlift₂_comp.comp Computable.snd)
    have hget : Computable fun w : FreeGroup (Fin n₁) ↦
        ((Encodable.decode (α := FreeGroup (Fin k)) (Nat.find (hP_ex w))).map lift₂).getD 1 :=
      Computable.option_getD hopt (Computable.const (1 : FreeGroup (Fin n₂)))
    exact hget.of_eq fun w ↦ by
      dsimp only [f]
      cases Encodable.decode (α := FreeGroup (Fin k)) (Nat.find (hP_ex w)) <;> rfl
  refine ⟨f, hf_comp, fun w hw ↦ ?_⟩
  have hspec := Nat.find_spec (hP_ex w)
  rcases hspec with hnot | ⟨u, hdec, huEq⟩
  · exact (hnot hw).elim
  · simp only [f, hdec]
    rw [hcomm₂ u]
    congr 1
    exact Subtype.ext (by rw [← hcomm₁ u, huEq])

/-- **Computable right factorization along a finitely generated subgroup**: if `S : Set G` and
`S * (H : Set G)` have decidable membership in `G` and `H : Subgroup G` is finitely generated, then
there exists a total computable function `split : FreeGroup (Fin n) → FreeGroup (Fin n)` such that
whenever `φ w ∈ S * (H : Set G)`, `φ (split w) ∈ H` and `φ w * (φ (split w))⁻¹ ∈ S`. -/
theorem exists_computable_factor_mul_fg {G : Type u} [Group G]
    {n : ℕ} {φ : FreeGroup (Fin n) →* G} (hφ : Function.Surjective φ)
    {S : Set G} (hS : HasDecidableMem S)
    {H : Subgroup G} [Group.FG H] (hSH : HasDecidableMem (S * (H : Set G))) :
    ∃ split : FreeGroup (Fin n) → FreeGroup (Fin n),
      Computable split ∧ ∀ w : FreeGroup (Fin n), φ w ∈ S * (H : Set G) →
        φ (split w) ∈ H ∧ φ w * (φ (split w))⁻¹ ∈ S := by
  classical
  obtain ⟨k, ⟨PH⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp ‹Group.FG H›
  have hPH_surj : Function.Surjective PH.lift := PH.lift_surjective
  choose g hg using fun i : Fin k ↦ hφ (PH.lift (FreeGroup.of i) : G)
  let liftH : FreeGroup (Fin k) →* FreeGroup (Fin n) := FreeGroup.lift g
  have hliftH_comp : Computable liftH := FreeGroup.computable_lift (Primrec.dom_finite g).to_comp
  have hcommH : ∀ u : FreeGroup (Fin k), φ (liftH u) = (PH.lift u : G) := fun u ↦ by
    have : φ.comp liftH = H.subtype.comp PH.lift := by ext i; simp [liftH, hg]
    exact DFunLike.congr_fun this u
  have hS_comp : ComputablePred fun w : FreeGroup (Fin n) ↦ φ w ∈ S :=
    (hasDecidableMem_iff_of_surjective hφ).mp hS
  have hSH_comp : ComputablePred fun w : FreeGroup (Fin n) ↦ φ w ∈ S * (H : Set G) :=
    (hasDecidableMem_iff_of_surjective hφ).mp hSH
  let P : FreeGroup (Fin n) → ℕ → Prop := fun w m ↦
    φ w ∉ S * (H : Set G) ∨
      ∃ u : FreeGroup (Fin k), Encodable.decode m = some u ∧ φ (w * (liftH u)⁻¹) ∈ S
  have hP_ex : ∀ w : FreeGroup (Fin n), ∃ m : ℕ, P w m := fun w ↦ by
    by_cases hw : φ w ∈ S * (H : Set G)
    · obtain ⟨s, hs, h, hh, hsh⟩ := hw
      obtain ⟨u, hu⟩ := hPH_surj ⟨h, hh⟩
      refine ⟨Encodable.encode u, Or.inr ⟨u, Encodable.encodek u, ?_⟩⟩
      rw [map_mul, map_inv, hcommH u, hu, ← hsh]
      simpa using hs
    · exact ⟨0, Or.inl hw⟩
  have hP_comp : ComputablePred fun p : FreeGroup (Fin n) × ℕ ↦ P p.1 p.2 := by
    have h1 : ComputablePred fun p : FreeGroup (Fin n) × ℕ ↦ φ p.1 ∉ S * (H : Set G) :=
      ComputablePred.computable_of_manyOneReducible ⟨Prod.fst, Computable.fst, fun _ ↦ Iff.rfl⟩
        hSH_comp.not
    have hdec : Computable fun p : FreeGroup (Fin n) × ℕ ↦
        (Encodable.decode (α := FreeGroup (Fin k)) p.2) :=
      Primrec.decode.to_comp.comp Computable.snd
    have hmatch : ComputablePred fun q : (FreeGroup (Fin n) × ℕ) × FreeGroup (Fin k) ↦
        φ (q.1.1 * (liftH q.2)⁻¹) ∈ S :=
      ComputablePred.computable_of_manyOneReducible
        ⟨fun q ↦ q.1.1 * (liftH q.2)⁻¹,
          (Computable.fst.comp Computable.fst).mul (hliftH_comp.comp Computable.snd).inv,
          fun _ ↦ Iff.rfl⟩ hS_comp
    have h2 : ComputablePred fun p : FreeGroup (Fin n) × ℕ ↦
        ∃ u : FreeGroup (Fin k), Encodable.decode p.2 = some u ∧ φ (p.1 * (liftH u)⁻¹) ∈ S :=
      ComputablePred.exists_eq_some_and hdec hmatch
    have hunion := (h1.not.and h2.not).not
    exact hunion.of_eq fun p ↦ by
      dsimp only [P]
      by_cases h : φ p.1 ∈ S * (H : Set G) <;> simp [h]
  have hfind_comp : Computable fun w : FreeGroup (Fin n) ↦ Nat.find (hP_ex w) :=
    Computable.find hP_comp hP_ex
  let split : FreeGroup (Fin n) → FreeGroup (Fin n) := fun w ↦
    match Encodable.decode (α := FreeGroup (Fin k)) (Nat.find (hP_ex w)) with
    | some u => liftH u
    | none => 1
  have hsplit_comp : Computable split := by
    have hopt : Computable fun w : FreeGroup (Fin n) ↦
        (Encodable.decode (α := FreeGroup (Fin k)) (Nat.find (hP_ex w))).map liftH :=
      Computable.option_map (Primrec.decode.to_comp.comp hfind_comp)
        (hliftH_comp.comp Computable.snd)
    have hget : Computable fun w : FreeGroup (Fin n) ↦
        ((Encodable.decode (α := FreeGroup (Fin k)) (Nat.find (hP_ex w))).map liftH).getD 1 :=
      Computable.option_getD hopt (Computable.const (1 : FreeGroup (Fin n)))
    exact hget.of_eq fun w ↦ by
      dsimp only [split]
      cases Encodable.decode (α := FreeGroup (Fin k)) (Nat.find (hP_ex w)) <;> rfl
  refine ⟨split, hsplit_comp, fun w hw ↦ ?_⟩
  have hspec := Nat.find_spec (hP_ex w)
  rcases hspec with hnot | ⟨u, hdec, huS⟩
  · exact (hnot hw).elim
  · simp only [split, hdec]
    refine ⟨?_, ?_⟩
    · rw [hcommH u]; exact (PH.lift u).property
    · simpa [map_mul, map_inv] using huS

/-- In a free group `FreeGroup (Fin n)`, any subset with a computable predicate on
`FreeGroup (Fin n)` has `HasDecidableMem`. -/
theorem hasDecidableMem_freeGroup_fin_iff {n : ℕ} (S : Set (FreeGroup (Fin n))) :
    HasDecidableMem S ↔ ComputablePred (· ∈ S) :=
  hasDecidableMem_iff_of_surjective (φ := MonoidHom.id (FreeGroup (Fin n))) Function.surjective_id

end ComputableLifts

end PaperLib.Group

end
