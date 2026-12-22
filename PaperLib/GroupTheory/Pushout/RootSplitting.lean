module

public import PaperLib.GroupTheory.Pushout.Amalgamated
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.Index
public import TauCeti.GroupTheory.GTree.Basic

import PaperLib.GroupTheory.Pushout.FactorNormalForm
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Free Decomposability, Amalgamated and Abelian Splittings, and Root Splittings
This module defines free factors (`Group.IsFreeFactor`), free (in)decomposability and relative
free (in)decomposability (`Group.IsFreelyDecomposable`, `Group.IsFreelyIndecomposable`,
`Group.IsFreelyDecomposableRel`, `Group.IsFreelyIndecomposableRel`), nontrivial amalgamated free
product splittings (`Group.IsAmalgamatedSplitting`), nontrivial abelian splittings on $G$-trees
(`Group.IsAbelianSplitting`), and root splittings (`Group.RootSplitting`,
`Group.RootSplitting.order`, `Group.RootSplitting.IsEssential`,
`Group.AdmitsEssentialRootSplitting`, `Group.NoQuotientAdmitsEssentialRootSplitting`,
`Group.NoQuotientAdmitsAbelianSplitting`).

## Main declarations
* `Group.IsFreeFactor`, `Group.IsFreelyDecomposable`, `Group.IsFreelyIndecomposable`,
  `Group.IsFreelyDecomposableRel`, `Group.IsFreelyIndecomposableRel`: free factors and (relative)
  free decompositions with isomorphism invariance.
* `Group.IsAmalgamatedSplitting`, `Group.IsAmalgamatedSplitting.not_isMulCommutative`:
  nontrivial amalgamated free product splittings and their non-commutativity via Serre alternating
  normal forms.
* `Group.IsAbelianSplitting`, `Group.isAbelianSplitting_iff_of_mulEquiv`: nontrivial actions on
  $G$-trees with abelian edge stabilizers.
* `Group.RootSplitting`, `Group.RootSplitting.order`, `Group.RootSplitting.one_lt_order`,
  `Group.RootSplitting.IsNonEssential`, `Group.RootSplitting.IsEssential`,
  `Group.RootSplitting.isEssential_of_isFreelyIndecomposable`: root splittings, strict positivity
  of index $1 < [B : C]$, and essentiality for freely indecomposable groups.
* `Group.AdmitsRootSplitting`, `Group.AdmitsEssentialRootSplitting`,
  `Group.NoQuotientAdmitsEssentialRootSplitting`, `Group.NoQuotientAdmitsAbelianSplitting`:
  existence and quotient-avoidance predicates, with isomorphism invariance and concrete positive
  and negative witnesses under standard Lean axioms.

## References

* Shrinit Singh, *Subgroup measures and profinite rigidity in free groups*, arXiv:2602.12815
  (2026) (source licensed under CC BY 4.0).
-/

public section

universe u

namespace Group

/-! ### 1. Free Factors and Free Decomposability -/

section FreeFactors

/-- A subgroup $H \le G$ is a **free factor** of $G$ if there exists a complementary subgroup
$K \le G$ such that the canonical homomorphism $H \ast K \to^* G$ induced by the subgroup
inclusions is bijective. -/
def IsFreeFactor (G : Type*) [Group G] (H : Subgroup G) : Prop :=
  ∃ K : Subgroup G, Function.Bijective (Monoid.Coprod.lift H.subtype K.subtype)

/-- Definitional unfolding of `Group.IsFreeFactor`. -/
theorem isFreeFactor_def (G : Type*) [Group G] (H : Subgroup G) :
    IsFreeFactor G H =
      (∃ K : Subgroup G, Function.Bijective (Monoid.Coprod.lift H.subtype K.subtype)) := by rfl

/-- Characterization of `Group.IsFreeFactor`. -/
@[simp] theorem isFreeFactor_iff {G : Type*} [Group G] {H : Subgroup G} :
    IsFreeFactor G H ↔
      ∃ K : Subgroup G, Function.Bijective (Monoid.Coprod.lift H.subtype K.subtype) := by rfl

/-- The trivial subgroup is a free factor of every group. -/
theorem isFreeFactor_bot (G : Type*) [Group G] : IsFreeFactor G ⊥ := by
  refine ⟨⊤, ?_⟩
  let f : Monoid.Coprod (⊥ : Subgroup G) (⊤ : Subgroup G) →* G :=
    Monoid.Coprod.lift (⊥ : Subgroup G).subtype (⊤ : Subgroup G).subtype
  let g : G →* Monoid.Coprod (⊥ : Subgroup G) (⊤ : Subgroup G) :=
    Monoid.Coprod.inr.comp Subgroup.topEquiv.symm.toMonoidHom
  have hfg : f.comp g = MonoidHom.id G := by apply MonoidHom.ext; intro x; simp [f, g]
  have hgf : g.comp f = MonoidHom.id _ := by
    apply Monoid.Coprod.hom_ext
    · apply MonoidHom.ext; rintro ⟨x, hx⟩
      have hx1 : x = 1 := Subgroup.mem_bot.mp hx
      subst hx1
      have h1 : (⟨1, hx⟩ : (⊥ : Subgroup G)) = 1 := rfl
      simp [f, g, h1]
    · apply MonoidHom.ext; rintro ⟨x, _⟩
      change Monoid.Coprod.inr (Subgroup.topEquiv.symm x) = Monoid.Coprod.inr ⟨x, _⟩
      rfl
  exact (MonoidHom.toMulEquiv f g hgf hfg).bijective

/-- The whole group is a free factor of itself. -/
theorem isFreeFactor_top (G : Type*) [Group G] : IsFreeFactor G ⊤ := by
  refine ⟨⊥, ?_⟩
  let f : Monoid.Coprod (⊤ : Subgroup G) (⊥ : Subgroup G) →* G :=
    Monoid.Coprod.lift (⊤ : Subgroup G).subtype (⊥ : Subgroup G).subtype
  let g : G →* Monoid.Coprod (⊤ : Subgroup G) (⊥ : Subgroup G) :=
    Monoid.Coprod.inl.comp Subgroup.topEquiv.symm.toMonoidHom
  have hfg : f.comp g = MonoidHom.id G := by apply MonoidHom.ext; intro x; simp [f, g]
  have hgf : g.comp f = MonoidHom.id _ := by
    apply Monoid.Coprod.hom_ext
    · apply MonoidHom.ext; rintro ⟨x, _⟩
      change Monoid.Coprod.inl (Subgroup.topEquiv.symm x) = Monoid.Coprod.inl ⟨x, _⟩
      rfl
    · apply MonoidHom.ext; rintro ⟨x, hx⟩
      have hx1 : x = 1 := Subgroup.mem_bot.mp hx
      subst hx1
      have h1 : (⟨1, hx⟩ : (⊥ : Subgroup G)) = 1 := rfl
      simp [f, g, h1]
  exact (MonoidHom.toMulEquiv f g hgf hfg).bijective

/-- A proper free factor admits a nontrivial complementary free factor. -/
theorem IsFreeFactor.exists_nontrivial_complement_of_ne_top {G : Type*} [Group G]
    {H : Subgroup G} (hH : IsFreeFactor G H) (hne : H ≠ ⊤) :
    ∃ K : Subgroup G, Nontrivial K ∧
      Function.Bijective (Monoid.Coprod.lift H.subtype K.subtype) := by
  obtain ⟨K, hbij⟩ := hH
  refine ⟨K, ?_, hbij⟩
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  apply hne
  rw [eq_top_iff]
  intro g _
  obtain ⟨w, rfl⟩ := hbij.2 g
  have hmem : ∀ u : Monoid.Coprod H K, Monoid.Coprod.lift H.subtype K.subtype u ∈ H := fun u ↦ by
    induction u using Monoid.Coprod.induction_on with
    | inl h => simp
    | inr k =>
      have hk : k = 1 := Subsingleton.elim k 1
      simp [hk]
    | mul _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  exact hmem w

/-- A group $G$ is **freely decomposable** if it is isomorphic to the free product $A \ast B$ of
two nontrivial groups $A$ and $B$. -/
def IsFreelyDecomposable (G : Type u) [Group G] : Prop :=
  ∃ (A B : Type u) (_ : Group A) (_ : Group B),
    Nontrivial A ∧ Nontrivial B ∧ Nonempty (G ≃* Monoid.Coprod A B)

/-- Definitional unfolding of `Group.IsFreelyDecomposable`. -/
theorem isFreelyDecomposable_def (G : Type u) [Group G] :
    IsFreelyDecomposable G =
      (∃ (A B : Type u) (_ : Group A) (_ : Group B),
        Nontrivial A ∧ Nontrivial B ∧ Nonempty (G ≃* Monoid.Coprod A B)) := by rfl

/-- Characterization of `Group.IsFreelyDecomposable`. -/
@[simp] theorem isFreelyDecomposable_iff {G : Type u} [Group G] :
    IsFreelyDecomposable G ↔
      ∃ (A B : Type u) (_ : Group A) (_ : Group B),
        Nontrivial A ∧ Nontrivial B ∧ Nonempty (G ≃* Monoid.Coprod A B) := by rfl

/-- A group $G$ is **freely indecomposable** if it is not freely decomposable. -/
def IsFreelyIndecomposable (G : Type u) [Group G] : Prop := ¬ IsFreelyDecomposable G

/-- Definitional unfolding of `Group.IsFreelyIndecomposable`. -/
theorem isFreelyIndecomposable_def (G : Type u) [Group G] :
    IsFreelyIndecomposable G = ¬ IsFreelyDecomposable G := by rfl

/-- Characterization of `Group.IsFreelyIndecomposable`. -/
@[simp] theorem isFreelyIndecomposable_iff {G : Type u} [Group G] :
    IsFreelyIndecomposable G ↔ ¬ IsFreelyDecomposable G := by rfl

/-- Isomorphism invariance of `Group.IsFreelyDecomposable`. -/
theorem isFreelyDecomposable_iff_of_mulEquiv {G H : Type u} [Group G] [Group H]
    (e : G ≃* H) : IsFreelyDecomposable G ↔ IsFreelyDecomposable H := by
  constructor
  · rintro ⟨A, B, _, _, hA, hB, ⟨φ⟩⟩
    exact ⟨A, B, inferInstance, inferInstance, hA, hB, ⟨e.symm.trans φ⟩⟩
  · rintro ⟨A, B, _, _, hA, hB, ⟨φ⟩⟩
    exact ⟨A, B, inferInstance, inferInstance, hA, hB, ⟨e.trans φ⟩⟩

/-- Isomorphism invariance of `Group.IsFreelyIndecomposable`. -/
theorem isFreelyIndecomposable_iff_of_mulEquiv {G H : Type u} [Group G] [Group H]
    (e : G ≃* H) : IsFreelyIndecomposable G ↔ IsFreelyIndecomposable H :=
  not_congr (isFreelyDecomposable_iff_of_mulEquiv e)

/-- A group $G$ is **freely decomposable relative to** a family $\mathcal{H}$ of subgroups if
there is a nontrivial free decomposition $e : G \simeq^* A \ast B$ such that every $H \in
\mathcal{H}$ is conjugate in $A \ast B$ into one of the two free factors. -/
def IsFreelyDecomposableRel (G : Type u) [Group G] (ℋ : Set (Subgroup G)) : Prop :=
  ∃ (A B : Type u) (_ : Group A) (_ : Group B) (e : G ≃* Monoid.Coprod A B),
    Nontrivial A ∧ Nontrivial B ∧
    ∀ H ∈ ℋ, ∃ g : Monoid.Coprod A B,
      (H.map e.toMonoidHom).map (MulAut.conj g).toMonoidHom ≤ Monoid.Coprod.inl.range ∨
      (H.map e.toMonoidHom).map (MulAut.conj g).toMonoidHom ≤ Monoid.Coprod.inr.range

/-- Definitional unfolding of `Group.IsFreelyDecomposableRel`. -/
theorem isFreelyDecomposableRel_def (G : Type u) [Group G] (ℋ : Set (Subgroup G)) :
    IsFreelyDecomposableRel G ℋ =
      (∃ (A B : Type u) (_ : Group A) (_ : Group B) (e : G ≃* Monoid.Coprod A B),
        Nontrivial A ∧ Nontrivial B ∧
        ∀ H ∈ ℋ, ∃ g : Monoid.Coprod A B,
          (H.map e.toMonoidHom).map (MulAut.conj g).toMonoidHom ≤ Monoid.Coprod.inl.range ∨
          (H.map e.toMonoidHom).map (MulAut.conj g).toMonoidHom ≤
            Monoid.Coprod.inr.range) := by rfl

/-- Characterization of `Group.IsFreelyDecomposableRel`. -/
@[simp] theorem isFreelyDecomposableRel_iff {G : Type u} [Group G] {ℋ : Set (Subgroup G)} :
    IsFreelyDecomposableRel G ℋ ↔
      ∃ (A B : Type u) (_ : Group A) (_ : Group B) (e : G ≃* Monoid.Coprod A B),
        Nontrivial A ∧ Nontrivial B ∧
        ∀ H ∈ ℋ, ∃ g : Monoid.Coprod A B,
          (H.map e.toMonoidHom).map (MulAut.conj g).toMonoidHom ≤ Monoid.Coprod.inl.range ∨
          (H.map e.toMonoidHom).map (MulAut.conj g).toMonoidHom ≤
            Monoid.Coprod.inr.range := by rfl

/-- A group $G$ is **freely indecomposable relative to** $\mathcal{H}$ if it is not freely
decomposable relative to $\mathcal{H}$. -/
def IsFreelyIndecomposableRel (G : Type u) [Group G] (ℋ : Set (Subgroup G)) : Prop :=
  ¬ IsFreelyDecomposableRel G ℋ

/-- Definitional unfolding of `Group.IsFreelyIndecomposableRel`. -/
theorem isFreelyIndecomposableRel_def (G : Type u) [Group G] (ℋ : Set (Subgroup G)) :
    IsFreelyIndecomposableRel G ℋ = ¬ IsFreelyDecomposableRel G ℋ := by rfl

/-- Characterization of `Group.IsFreelyIndecomposableRel`. -/
@[simp] theorem isFreelyIndecomposableRel_iff {G : Type u} [Group G] {ℋ : Set (Subgroup G)} :
    IsFreelyIndecomposableRel G ℋ ↔ ¬ IsFreelyDecomposableRel G ℋ := by rfl

/-- Relative free decomposability implies ordinary free decomposability. -/
theorem IsFreelyDecomposableRel.isFreelyDecomposable {G : Type u} [Group G]
    {ℋ : Set (Subgroup G)} (h : IsFreelyDecomposableRel G ℋ) : IsFreelyDecomposable G := by
  obtain ⟨A, B, _, _, e, hA, hB, _⟩ := h
  exact ⟨A, B, inferInstance, inferInstance, hA, hB, ⟨e⟩⟩

/-- Ordinary free indecomposability implies relative free indecomposability. -/
theorem IsFreelyIndecomposable.isFreelyIndecomposableRel {G : Type u} [Group G]
    (h : IsFreelyIndecomposable G) (ℋ : Set (Subgroup G)) :
    IsFreelyIndecomposableRel G ℋ := fun hrel ↦ h hrel.isFreelyDecomposable

/-- Relative free decomposability with respect to $\emptyset$ coincides with
`Group.IsFreelyDecomposable`. -/
theorem isFreelyDecomposableRel_empty_iff (G : Type u) [Group G] :
    IsFreelyDecomposableRel G ∅ ↔ IsFreelyDecomposable G := by
  constructor
  · exact IsFreelyDecomposableRel.isFreelyDecomposable
  · rintro ⟨A, B, _, _, hA, hB, ⟨e⟩⟩
    exact ⟨A, B, inferInstance, inferInstance, e, hA, hB, fun _ hmem ↦ False.elim hmem⟩

/-- Isomorphism invariance of `Group.IsFreelyDecomposableRel` under pushing forward the
peripheral family along `e : G ≃* H`. -/
theorem isFreelyDecomposableRel_iff_of_mulEquiv {G H : Type u} [Group G] [Group H]
    (e : G ≃* H) (ℋ : Set (Subgroup G)) :
    IsFreelyDecomposableRel G ℋ ↔
      IsFreelyDecomposableRel H ((fun K : Subgroup G ↦ K.map e.toMonoidHom) '' ℋ) := by
  constructor
  · rintro ⟨A, B, _, _, φ, hA, hB, hconj⟩
    refine ⟨A, B, inferInstance, inferInstance, e.symm.trans φ, hA, hB, ?_⟩
    rintro _ ⟨K, hK, rfl⟩
    have hmap : (K.map e.toMonoidHom).map (e.symm.trans φ).toMonoidHom = K.map φ.toMonoidHom := by
      rw [Subgroup.map_map]; congr 1; apply MonoidHom.ext; intro x; simp
    rw [hmap]; exact hconj K hK
  · rintro ⟨A, B, _, _, φ, hA, hB, hconj⟩
    refine ⟨A, B, inferInstance, inferInstance, e.trans φ, hA, hB, fun K hK ↦ ?_⟩
    have hmap : K.map (e.trans φ).toMonoidHom = (K.map e.toMonoidHom).map φ.toMonoidHom := by
      rw [Subgroup.map_map]; rfl
    rw [hmap]; exact hconj (K.map e.toMonoidHom) ⟨K, hK, rfl⟩

/-- Isomorphism invariance of `Group.IsFreelyIndecomposableRel`. -/
theorem isFreelyIndecomposableRel_iff_of_mulEquiv {G H : Type u} [Group G] [Group H]
    (e : G ≃* H) (ℋ : Set (Subgroup G)) :
    IsFreelyIndecomposableRel G ℋ ↔
      IsFreelyIndecomposableRel H ((fun K : Subgroup G ↦ K.map e.toMonoidHom) '' ℋ) :=
  not_congr (isFreelyDecomposableRel_iff_of_mulEquiv e ℋ)

end FreeFactors

/-! ### 2. Amalgamated Splittings and Abelian Splittings -/

section AmalgamatedAndAbelian

/-- Four group homomorphisms $(i_A : C \to^* A,\, i_B : C \to^* B,\, j_A : A \to^* G,\,
j_B : B \to^* G)$ form a **nontrivial amalgamated splitting** $G \cong A \ast_C B$ if they form
a universal pushout square of groups with injective span maps whose images are proper subgroups
of $A$ and $B$. -/
def IsAmalgamatedSplitting (G : Type u) [Group G] (A B C : Type u)
    [Group A] [Group B] [Group C]
    (iA : C →* A) (iB : C →* B) (jA : A →* G) (jB : B →* G) : Prop :=
  Group.IsPushoutSquare.{u} iA iB jA jB ∧
    Function.Injective iA ∧ Function.Injective iB ∧ iA.range ≠ ⊤ ∧ iB.range ≠ ⊤

/-- Definitional unfolding of `Group.IsAmalgamatedSplitting`. -/
theorem isAmalgamatedSplitting_def (G : Type u) [Group G] (A B C : Type u)
    [Group A] [Group B] [Group C]
    (iA : C →* A) (iB : C →* B) (jA : A →* G) (jB : B →* G) :
    IsAmalgamatedSplitting G A B C iA iB jA jB =
      (Group.IsPushoutSquare.{u} iA iB jA jB ∧
        Function.Injective iA ∧ Function.Injective iB ∧ iA.range ≠ ⊤ ∧ iB.range ≠ ⊤) := by rfl

/-- Characterization of `Group.IsAmalgamatedSplitting`. -/
@[simp] theorem isAmalgamatedSplitting_iff {G A B C : Type u}
    [Group G] [Group A] [Group B] [Group C]
    {iA : C →* A} {iB : C →* B} {jA : A →* G} {jB : B →* G} :
    IsAmalgamatedSplitting G A B C iA iB jA jB ↔
      Group.IsPushoutSquare.{u} iA iB jA jB ∧
        Function.Injective iA ∧ Function.Injective iB ∧ iA.range ≠ ⊤ ∧ iB.range ≠ ⊤ := by rfl

private lemma nontrivial_of_subgroup_ne_top {G : Type*} [Group G] {H : Subgroup G}
    (hH : H ≠ ⊤) : Nontrivial G := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  apply hH; rw [eq_top_iff]; intro x _; rw [Subsingleton.elim x 1]; exact H.one_mem

/-- The left factor $A$ in a nontrivial amalgamated splitting is nontrivial. -/
theorem IsAmalgamatedSplitting.nontrivial_left {G A B C : Type u}
    [Group G] [Group A] [Group B] [Group C]
    {iA : C →* A} {iB : C →* B} {jA : A →* G} {jB : B →* G}
    (h : IsAmalgamatedSplitting G A B C iA iB jA jB) : Nontrivial A :=
  nontrivial_of_subgroup_ne_top h.2.2.2.1

/-- The right factor $B$ in a nontrivial amalgamated splitting is nontrivial. -/
theorem IsAmalgamatedSplitting.nontrivial_right {G A B C : Type u}
    [Group G] [Group A] [Group B] [Group C]
    {iA : C →* A} {iB : C →* B} {jA : A →* G} {jB : B →* G}
    (h : IsAmalgamatedSplitting G A B C iA iB jA jB) : Nontrivial B :=
  nontrivial_of_subgroup_ne_top h.2.2.2.2

/-- Every group admitting a nontrivial amalgamated splitting $A \ast_C B$ ($C \neq A$, $C \neq B$)
is non-abelian. -/
theorem IsAmalgamatedSplitting.not_isMulCommutative {G A B C : Type u}
    [Group G] [Group A] [Group B] [Group C]
    {iA : C →* A} {iB : C →* B} {jA : A →* G} {jB : B →* G}
    (h : IsAmalgamatedSplitting G A B C iA iB jA jB) : ¬ IsMulCommutative G := by
  intro hcommG
  obtain ⟨hpush, hiA, hiB, hneA, hneB⟩ := h
  have exists_notMem : ∀ {K : Type u} [Group K] (H : Subgroup K), H ≠ ⊤ → ∃ x : K, x ∉ H := by
    intro K _ H hH; by_contra hall; push Not at hall
    exact hH (eq_top_iff.mpr fun x _ ↦ hall x)
  obtain ⟨a, ha⟩ := exists_notMem iA.range hneA
  obtain ⟨b, hb⟩ := exists_notMem iB.range hneB
  let φ : ∀ b : Bool, C →* Bool.rec (motive := fun _ ↦ Type u) A B b :=
    Bool.rec (motive := fun b ↦ C →* Bool.rec (motive := fun _ ↦ Type u) A B b) iA iB
  have hφ : ∀ b : Bool, Function.Injective (φ b) := Bool.rec hiA hiB
  have hsq : iA.IsCommutingSquare iB
      (Monoid.PushoutI.of (G := Bool.rec (motive := fun _ ↦ Type u) A B) (φ := φ) false)
      (Monoid.PushoutI.of (G := Bool.rec (motive := fun _ ↦ Type u) A B) (φ := φ) true) := by
    rw [MonoidHom.isCommutingSquare_iff_forall]
    intro c
    exact (Monoid.PushoutI.of_apply_eq_base
        (G := Bool.rec (motive := fun _ ↦ Type u) A B) φ false c).trans
      (Monoid.PushoutI.of_apply_eq_base
        (G := Bool.rec (motive := fun _ ↦ Type u) A B) φ true c).symm
  let Φ : G →* Monoid.PushoutI φ :=
    hpush.desc
      (Monoid.PushoutI.of (G := Bool.rec (motive := fun _ ↦ Type u) A B) (φ := φ) false)
      (Monoid.PushoutI.of (G := Bool.rec (motive := fun _ ↦ Type u) A B) (φ := φ) true) hsq
  have hprod_eq :
      Monoid.PushoutI.of (G := Bool.rec (motive := fun _ ↦ Type u) A B) (φ := φ) false a *
        Monoid.PushoutI.of (G := Bool.rec (motive := fun _ ↦ Type u) A B) (φ := φ) true b =
      Monoid.PushoutI.of (G := Bool.rec (motive := fun _ ↦ Type u) A B) (φ := φ) true b *
        Monoid.PushoutI.of (G := Bool.rec (motive := fun _ ↦ Type u) A B) (φ := φ) false a := by
    simpa [Φ] using congrArg Φ (hcommG.is_comm.comm (jA a) (jB b))
  let l₁ : List (Σ i : Bool, Bool.rec (motive := fun _ ↦ Type u) A B i) :=
    [⟨false, a⟩, ⟨true, b⟩]
  let l₂ : List (Σ i : Bool, Bool.rec (motive := fun _ ↦ Type u) A B i) :=
    [⟨true, b⟩, ⟨false, a⟩]
  have hl₁ : Monoid.PushoutI.IsAlternatingWord φ l₁ := by
    rw [Monoid.PushoutI.isAlternatingWord_cons_cons, Monoid.PushoutI.isAlternatingWord_singleton]
    exact ⟨Bool.false_ne_true, ha, hb⟩
  have hl₂ : Monoid.PushoutI.IsAlternatingWord φ l₂ := by
    rw [Monoid.PushoutI.isAlternatingWord_cons_cons, Monoid.PushoutI.isAlternatingWord_singleton]
    exact ⟨Bool.false_ne_true.symm, hb, ha⟩
  have hfst := Monoid.PushoutI.map_fst_eq_of_alternatingProd_eq hφ hl₁ hl₂ (by
    simpa [l₁, l₂] using hprod_eq)
  simp [l₁, l₂] at hfst

/-- A group $G$ admits an **abelian splitting** if it acts without inversions and without a
global fixed vertex on a $G$-tree whose edge stabilizers are abelian. -/
def IsAbelianSplitting (G : Type u) [Group G] : Prop :=
  ∃ T : TauCeti.GTree.{u, u} G,
    ¬ (∃ v : T.V, ∀ g : G, g • v = v) ∧
    ∀ e : T.E, IsMulCommutative (MulAction.stabilizer G e)

/-- Definitional unfolding of `Group.IsAbelianSplitting`. -/
theorem isAbelianSplitting_def (G : Type u) [Group G] :
    IsAbelianSplitting G =
      (∃ T : TauCeti.GTree.{u, u} G,
        ¬ (∃ v : T.V, ∀ g : G, g • v = v) ∧
        ∀ e : T.E, IsMulCommutative (MulAction.stabilizer G e)) := by rfl

/-- Characterization of `Group.IsAbelianSplitting`. -/
@[simp] theorem isAbelianSplitting_iff {G : Type u} [Group G] :
    IsAbelianSplitting G ↔
      ∃ T : TauCeti.GTree.{u, u} G,
        ¬ (∃ v : T.V, ∀ g : G, g • v = v) ∧
        ∀ e : T.E, IsMulCommutative (MulAction.stabilizer G e) := by rfl

private def mapGTreeOfMulEquiv {G H : Type u} [Group G] [Group H]
    (e : G ≃* H) (T : TauCeti.GTree.{u, u} G) : TauCeti.GTree.{u, u} H where
  toSerreGraph := T.toSerreGraph
  isTree := T.isTree
  action := T.action.comp e.symm.toMonoidHom
  action_smul_ne_rev h d := T.action_smul_ne_rev (e.symm h) d

/-- Isomorphism invariance of `Group.IsAbelianSplitting`. -/
theorem isAbelianSplitting_iff_of_mulEquiv {G H : Type u} [Group G] [Group H]
    (e : G ≃* H) : IsAbelianSplitting G ↔ IsAbelianSplitting H := by
  have hfwd : ∀ {A B : Type u} [Group A] [Group B], (A ≃* B) →
      IsAbelianSplitting A → IsAbelianSplitting B := by
    intro A B _ _ f ⟨T, hnofix, hcomm⟩
    refine ⟨mapGTreeOfMulEquiv f T, ?_, ?_⟩
    · rintro ⟨v, hv⟩
      let v' : T.V := v
      refine hnofix ⟨v', fun a ↦ ?_⟩
      have ha : T.action (f.symm (f a)) • v' = v' := hv (f a)
      simpa [TauCeti.GTree.smul_vertex_def] using ha
    · intro d
      refine ⟨⟨fun ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ ↦ Subtype.ext ?_⟩⟩
      have hc := (hcomm d).is_comm.comm ⟨f.symm b₁, hb₁⟩ ⟨f.symm b₂, hb₂⟩
      have hsym : f.symm (b₁ * b₂) = f.symm (b₂ * b₁) := by
        simpa [map_mul] using congrArg Subtype.val hc
      exact f.symm.injective hsym
  exact ⟨hfwd e, hfwd e.symm⟩

end AmalgamatedAndAbelian

/-! ### 3. Root Splittings and Essentiality -/

section RootSplitting

/-- A **root splitting** of a group $G$ is a nontrivial amalgamated free product splitting
$G \cong A \ast_C B$ where $B$ is abelian and $i_B(C)$ has finite index in $B$. -/
structure RootSplitting (G : Type u) [Group G] where
  /-- Left factor group $A$. -/
  A : Type u
  /-- Abelian root factor group $B$. -/
  B : Type u
  /-- Amalgamated subgroup carrier $C$. -/
  C : Type u
  /-- Group instance on $A$. -/
  [groupA : Group A]
  /-- Group instance on $B$. -/
  [groupB : Group B]
  /-- Group instance on $C$. -/
  [groupC : Group C]
  /-- Embedding $C \hookrightarrow A$. -/
  iA : C →* A
  /-- Embedding $C \hookrightarrow B$. -/
  iB : C →* B
  /-- Left structural homomorphism $A \to^* G$. -/
  jA : A →* G
  /-- Right structural homomorphism $B \to^* G$. -/
  jB : B →* G
  /-- Nontrivial amalgamated free product condition $G \cong A \ast_C B$. -/
  isAmalgamated : IsAmalgamatedSplitting G A B C iA iB jA jB
  /-- Commutativity of the root factor $B$. -/
  commB : IsMulCommutative B
  /-- Finite index of $i_B(C)$ inside $B$. -/
  finiteIndex : iB.range.FiniteIndex

attribute [instance] RootSplitting.groupA RootSplitting.groupB RootSplitting.groupC
/-- The **order** of a root splitting $G \cong A \ast_C B$, defined as the index $[B : i_B(C)]$. -/
noncomputable def RootSplitting.order {G : Type u} [Group G] (S : RootSplitting G) : ℕ :=
  S.iB.range.index

/-- Definitional unfolding of `Group.RootSplitting.order`. -/
theorem RootSplitting.order_def {G : Type u} [Group G] (S : RootSplitting G) :
    S.order = S.iB.range.index := by rfl

/-- Every root splitting has order strictly greater than $1$. -/
theorem RootSplitting.one_lt_order {G : Type u} [Group G] (S : RootSplitting G) :
    1 < S.order := by
  rw [RootSplitting.order_def]
  have hne0 : S.iB.range.index ≠ 0 := S.finiteIndex.index_ne_zero
  have hne1 : S.iB.range.index ≠ 1 := fun h1 ↦
    S.isAmalgamated.2.2.2.2 (Subgroup.index_eq_one.mp h1)
  omega

/-- A root splitting $G \cong A \ast_C B$ is **non-essential** if $i_A(C)$ is a free factor of $A$
and $C \simeq^* B$. -/
def RootSplitting.IsNonEssential {G : Type u} [Group G] (S : RootSplitting G) : Prop :=
  Group.IsFreeFactor S.A S.iA.range ∧ Nonempty (S.C ≃* S.B)

/-- Definitional unfolding of `Group.RootSplitting.IsNonEssential`. -/
theorem RootSplitting.isNonEssential_def {G : Type u} [Group G] (S : RootSplitting G) :
    S.IsNonEssential = (Group.IsFreeFactor S.A S.iA.range ∧ Nonempty (S.C ≃* S.B)) := by rfl

/-- Characterization of `Group.RootSplitting.IsNonEssential`. -/
@[simp] theorem RootSplitting.isNonEssential_iff {G : Type u} [Group G] {S : RootSplitting G} :
    S.IsNonEssential ↔ Group.IsFreeFactor S.A S.iA.range ∧ Nonempty (S.C ≃* S.B) := by rfl

/-- A root splitting is **essential** if it is not non-essential. -/
def RootSplitting.IsEssential {G : Type u} [Group G] (S : RootSplitting G) : Prop :=
  ¬ S.IsNonEssential

/-- Definitional unfolding of `Group.RootSplitting.IsEssential`. -/
theorem RootSplitting.isEssential_def {G : Type u} [Group G] (S : RootSplitting G) :
    S.IsEssential = ¬ S.IsNonEssential := by rfl

/-- Characterization of `Group.RootSplitting.IsEssential`. -/
@[simp] theorem RootSplitting.isEssential_iff {G : Type u} [Group G] {S : RootSplitting G} :
    S.IsEssential ↔ ¬ S.IsNonEssential := by rfl

/-- Transport a root splitting along a group isomorphism `e : G ≃* H`. -/
@[expose]
def RootSplitting.mapMulEquiv {G H : Type u} [Group G] [Group H]
    (e : G ≃* H) (S : RootSplitting G) : RootSplitting H :=
  ⟨S.A, S.B, S.C, S.iA, S.iB, e.toMonoidHom.comp S.jA, e.toMonoidHom.comp S.jB,
    isAmalgamatedSplitting_iff.mpr
      ⟨(isAmalgamatedSplitting_iff.mp S.isAmalgamated).1.of_mulEquiv
          (e₀ := MulEquiv.refl S.C) (e₁ := MulEquiv.refl S.A)
          (e₂ := MulEquiv.refl S.B) (e := e) rfl rfl rfl rfl,
        (isAmalgamatedSplitting_iff.mp S.isAmalgamated).2.1,
        (isAmalgamatedSplitting_iff.mp S.isAmalgamated).2.2.1,
        (isAmalgamatedSplitting_iff.mp S.isAmalgamated).2.2.2.1,
        (isAmalgamatedSplitting_iff.mp S.isAmalgamated).2.2.2.2⟩,
    S.commB, S.finiteIndex⟩

/-- Left factor carrier of `RootSplitting.mapMulEquiv`. -/
@[simp] theorem RootSplitting.mapMulEquiv_A {G H : Type u} [Group G] [Group H]
    (e : G ≃* H) (S : RootSplitting G) : (S.mapMulEquiv e).A = S.A := by rfl

/-- Right factor carrier of `RootSplitting.mapMulEquiv`. -/
@[simp] theorem RootSplitting.mapMulEquiv_B {G H : Type u} [Group G] [Group H]
    (e : G ≃* H) (S : RootSplitting G) : (S.mapMulEquiv e).B = S.B := by rfl

/-- Amalgamated subgroup carrier of `RootSplitting.mapMulEquiv`. -/
@[simp] theorem RootSplitting.mapMulEquiv_C {G H : Type u} [Group G] [Group H]
    (e : G ≃* H) (S : RootSplitting G) : (S.mapMulEquiv e).C = S.C := by rfl

/-- Left embedding of `RootSplitting.mapMulEquiv`. -/
@[simp] theorem RootSplitting.mapMulEquiv_iA {G H : Type u} [Group G] [Group H]
    (e : G ≃* H) (S : RootSplitting G) : (S.mapMulEquiv e).iA = S.iA := by rfl

/-- Right embedding of `RootSplitting.mapMulEquiv`. -/
@[simp] theorem RootSplitting.mapMulEquiv_iB {G H : Type u} [Group G] [Group H]
    (e : G ≃* H) (S : RootSplitting G) : (S.mapMulEquiv e).iB = S.iB := by rfl

/-- Left structural homomorphism of `RootSplitting.mapMulEquiv`. -/
@[simp] theorem RootSplitting.mapMulEquiv_jA {G H : Type u} [Group G] [Group H]
    (e : G ≃* H) (S : RootSplitting G) :
    (S.mapMulEquiv e).jA = e.toMonoidHom.comp S.jA := by rfl

/-- Right structural homomorphism of `RootSplitting.mapMulEquiv`. -/
@[simp] theorem RootSplitting.mapMulEquiv_jB {G H : Type u} [Group G] [Group H]
    (e : G ≃* H) (S : RootSplitting G) :
    (S.mapMulEquiv e).jB = e.toMonoidHom.comp S.jB := by rfl

/-- Transporting a root splitting along a group isomorphism preserves its order. -/
@[simp] theorem RootSplitting.order_mapMulEquiv {G H : Type u} [Group G] [Group H]
    (e : G ≃* H) (S : RootSplitting G) : (S.mapMulEquiv e).order = S.order := by rfl

/-- Transporting a root splitting along a group isomorphism preserves `IsNonEssential`. -/
theorem RootSplitting.isNonEssential_mapMulEquiv_iff {G H : Type u} [Group G] [Group H]
    (e : G ≃* H) (S : RootSplitting G) :
    (S.mapMulEquiv e).IsNonEssential ↔ S.IsNonEssential := by rfl

/-- Transporting a root splitting along a group isomorphism preserves `IsEssential`. -/
theorem RootSplitting.isEssential_mapMulEquiv_iff {G H : Type u} [Group G] [Group H]
    (e : G ≃* H) (S : RootSplitting G) :
    (S.mapMulEquiv e).IsEssential ↔ S.IsEssential := by rfl

/-- If $G \cong A \ast_C B$ is a root splitting in which $i_A(C)$ is a free factor of $A$, then
$G$ is freely decomposable (specifically $G \simeq^* K \ast B$ for a nontrivial complement
$K \le A$). -/
theorem RootSplitting.isFreelyDecomposable_of_isFreeFactor {G : Type u} [Group G]
    (S : RootSplitting G) (hff : IsFreeFactor S.A S.iA.range) :
    IsFreelyDecomposable G := by
  obtain ⟨hpush, hiA, _, hneA, _⟩ := S.isAmalgamated
  obtain ⟨K, hKnontriv, hKbij⟩ := hff.exists_nontrivial_complement_of_ne_top hneA
  have hBnontriv : Nontrivial S.B := S.isAmalgamated.nontrivial_right
  let eA : Monoid.Coprod S.iA.range K ≃* S.A := MulEquiv.ofBijective _ hKbij
  let eC : S.C ≃* S.iA.range := MulEquiv.ofBijective S.iA.rangeRestrict
    ⟨fun c₁ c₂ hc ↦ hiA (congrArg Subtype.val hc), fun ⟨_, c, hc⟩ ↦ ⟨c, Subtype.ext hc⟩⟩
  let gA : Monoid.Coprod S.iA.range K →* Monoid.Coprod K S.B :=
    Monoid.Coprod.lift
      (Monoid.Coprod.inr.comp (S.iB.comp eC.symm.toMonoidHom)) Monoid.Coprod.inl
  let fA : S.A →* Monoid.Coprod K S.B := gA.comp eA.symm.toMonoidHom
  let fB : S.B →* Monoid.Coprod K S.B := Monoid.Coprod.inr
  have heA_inl : ∀ c : S.C, eA.symm (S.iA c) = Monoid.Coprod.inl (eC c) := fun c ↦ by
    apply eA.injective; rw [eA.apply_symm_apply]; rfl
  have heA_inr : ∀ k : K, eA.symm k.val = Monoid.Coprod.inr k := fun k ↦ by
    apply eA.injective; rw [eA.apply_symm_apply]; rfl
  have hcomm : S.iA.IsCommutingSquare S.iB fA fB := by
    rw [MonoidHom.isCommutingSquare_iff_forall]
    intro c
    change gA (eA.symm (S.iA c)) = Monoid.Coprod.inr (S.iB c)
    rw [heA_inl c]; simp [gA]
  let φ : G →* Monoid.Coprod K S.B := hpush.desc fA fB hcomm
  let ψ : Monoid.Coprod K S.B →* G := Monoid.Coprod.lift (S.jA.comp K.subtype) S.jB
  have hφψ : φ.comp ψ = MonoidHom.id (Monoid.Coprod K S.B) := by
    apply Monoid.Coprod.hom_ext
    · apply MonoidHom.ext; intro k
      change φ (S.jA k.val) = Monoid.Coprod.inl k
      rw [hpush.desc_apply_left]; change gA (eA.symm k.val) = Monoid.Coprod.inl k
      rw [heA_inr k]; simp [gA]
    · apply MonoidHom.ext; intro b
      change φ (S.jB b) = Monoid.Coprod.inr b
      rw [hpush.desc_apply_right]
  have hψφ : ψ.comp φ = MonoidHom.id G := by
    apply hpush.hom_ext_target
    · apply eA.comp_left_injective
      apply Monoid.Coprod.hom_ext
      · apply MonoidHom.ext; intro x
        obtain ⟨c, rfl⟩ := eC.surjective x
        have heAx : eA (Monoid.Coprod.inl (eC c)) = S.iA c := rfl
        change ψ (φ (S.jA (eA (Monoid.Coprod.inl (eC c))))) = S.jA (eA (Monoid.Coprod.inl (eC c)))
        rw [heAx, hpush.desc_apply_left]
        change ψ (gA (eA.symm (S.iA c))) = S.jA (S.iA c)
        rw [heA_inl c]
        have hgAc : gA (Monoid.Coprod.inl (eC c)) = Monoid.Coprod.inr (S.iB c) := by
          simp [gA]
        rw [hgAc]
        change S.jB (S.iB c) = S.jA (S.iA c)
        exact (DFunLike.congr_fun hpush.w c).symm
      · apply MonoidHom.ext; intro k
        have heAk : eA (Monoid.Coprod.inr k) = k.val := rfl
        change ψ (φ (S.jA (eA (Monoid.Coprod.inr k)))) = S.jA (eA (Monoid.Coprod.inr k))
        rw [heAk, hpush.desc_apply_left]
        change ψ (gA (eA.symm k.val)) = S.jA k.val
        rw [heA_inr k]; simp [gA, ψ]
    · apply MonoidHom.ext; intro b
      change ψ (φ (S.jB b)) = S.jB b
      rw [hpush.desc_apply_right]; rfl
  exact ⟨K, S.B, inferInstance, inferInstance, hKnontriv, hBnontriv,
    ⟨MonoidHom.toMulEquiv φ ψ hψφ hφψ⟩⟩

/-- In a freely indecomposable group, no root splitting can have $i_A(C)$ as a free factor of
$A$. -/
theorem RootSplitting.not_isFreeFactor_of_isFreelyIndecomposable {G : Type u} [Group G]
    (hG : IsFreelyIndecomposable G) (S : RootSplitting G) : ¬ IsFreeFactor S.A S.iA.range :=
  fun hff ↦ hG (S.isFreelyDecomposable_of_isFreeFactor hff)

/-- Every root splitting of a freely indecomposable group is essential. -/
theorem RootSplitting.isEssential_of_isFreelyIndecomposable {G : Type u} [Group G]
    (hG : IsFreelyIndecomposable G) (S : RootSplitting G) : S.IsEssential :=
  fun hne ↦ S.not_isFreeFactor_of_isFreelyIndecomposable hG hne.1

/-- A group $G$ **admits a root splitting** if `Group.RootSplitting G` is nonempty. -/
def AdmitsRootSplitting (G : Type u) [Group G] : Prop := Nonempty (RootSplitting G)

/-- Definitional unfolding of `Group.AdmitsRootSplitting`. -/
theorem admitsRootSplitting_def (G : Type u) [Group G] :
    AdmitsRootSplitting G = Nonempty (RootSplitting G) := by rfl

/-- Characterization of `Group.AdmitsRootSplitting`. -/
@[simp] theorem admitsRootSplitting_iff {G : Type u} [Group G] :
    AdmitsRootSplitting G ↔ Nonempty (RootSplitting G) := by rfl

/-- A group $G$ **admits an essential root splitting** if it admits a root splitting $S$
satisfying `S.IsEssential`. -/
def AdmitsEssentialRootSplitting (G : Type u) [Group G] : Prop :=
  ∃ S : RootSplitting G, S.IsEssential

/-- Definitional unfolding of `Group.AdmitsEssentialRootSplitting`. -/
theorem admitsEssentialRootSplitting_def (G : Type u) [Group G] :
    AdmitsEssentialRootSplitting G = (∃ S : RootSplitting G, S.IsEssential) := by rfl

/-- Characterization of `Group.AdmitsEssentialRootSplitting`. -/
@[simp] theorem admitsEssentialRootSplitting_iff {G : Type u} [Group G] :
    AdmitsEssentialRootSplitting G ↔ ∃ S : RootSplitting G, S.IsEssential := by rfl

/-- No quotient of $G$ admits an essential root splitting. -/
def NoQuotientAdmitsEssentialRootSplitting (G : Type u) [Group G] : Prop :=
  ∀ (N : Subgroup G) [N.Normal], ¬ AdmitsEssentialRootSplitting (G ⧸ N)

/-- Definitional unfolding of `Group.NoQuotientAdmitsEssentialRootSplitting`. -/
theorem noQuotientAdmitsEssentialRootSplitting_def (G : Type u) [Group G] :
    NoQuotientAdmitsEssentialRootSplitting G =
      (∀ (N : Subgroup G) [N.Normal], ¬ AdmitsEssentialRootSplitting (G ⧸ N)) := by rfl

/-- Characterization of `Group.NoQuotientAdmitsEssentialRootSplitting`. -/
@[simp] theorem noQuotientAdmitsEssentialRootSplitting_iff {G : Type u} [Group G] :
    NoQuotientAdmitsEssentialRootSplitting G ↔
      ∀ (N : Subgroup G) [N.Normal], ¬ AdmitsEssentialRootSplitting (G ⧸ N) := by rfl

/-- No quotient of $G$ admits an abelian splitting. -/
def NoQuotientAdmitsAbelianSplitting (G : Type u) [Group G] : Prop :=
  ∀ (N : Subgroup G) [N.Normal], ¬ IsAbelianSplitting (G ⧸ N)

/-- Definitional unfolding of `Group.NoQuotientAdmitsAbelianSplitting`. -/
theorem noQuotientAdmitsAbelianSplitting_def (G : Type u) [Group G] :
    NoQuotientAdmitsAbelianSplitting G =
      (∀ (N : Subgroup G) [N.Normal], ¬ IsAbelianSplitting (G ⧸ N)) := by rfl

/-- Characterization of `Group.NoQuotientAdmitsAbelianSplitting`. -/
@[simp] theorem noQuotientAdmitsAbelianSplitting_iff {G : Type u} [Group G] :
    NoQuotientAdmitsAbelianSplitting G ↔
      ∀ (N : Subgroup G) [N.Normal], ¬ IsAbelianSplitting (G ⧸ N) := by rfl

/-- Isomorphism invariance of `Group.AdmitsRootSplitting`. -/
theorem admitsRootSplitting_iff_of_mulEquiv {G H : Type u} [Group G] [Group H]
    (e : G ≃* H) : AdmitsRootSplitting G ↔ AdmitsRootSplitting H :=
  ⟨fun ⟨S⟩ ↦ ⟨S.mapMulEquiv e⟩, fun ⟨S⟩ ↦ ⟨S.mapMulEquiv e.symm⟩⟩

/-- Isomorphism invariance of `Group.AdmitsEssentialRootSplitting`. -/
theorem admitsEssentialRootSplitting_iff_of_mulEquiv {G H : Type u} [Group G] [Group H]
    (e : G ≃* H) : AdmitsEssentialRootSplitting G ↔ AdmitsEssentialRootSplitting H :=
  ⟨fun ⟨S, hS⟩ ↦ ⟨S.mapMulEquiv e, hS⟩, fun ⟨S, hS⟩ ↦ ⟨S.mapMulEquiv e.symm, hS⟩⟩

private lemma noQuotient_iff_of_mulEquiv {P : ∀ G : Type u, [Group G] → Prop}
    (hP : ∀ {A B : Type u} [Group A] [Group B], (A ≃* B) → (P A ↔ P B))
    {G H : Type u} [Group G] [Group H] (e : G ≃* H) :
    (∀ (N : Subgroup G) [N.Normal], ¬ P (G ⧸ N)) ↔
      (∀ (N : Subgroup H) [N.Normal], ¬ P (H ⧸ N)) := by
  have hfwd : ∀ {A B : Type u} [Group A] [Group B], (A ≃* B) →
      (∀ (N : Subgroup A) [N.Normal], ¬ P (A ⧸ N)) →
      (∀ (N : Subgroup B) [N.Normal], ¬ P (B ⧸ N)) := by
    intro A B _ _ f hA N _ hN
    let M : Subgroup A := N.comap f.toMonoidHom
    let eqv : A ⧸ M ≃* B ⧸ N :=
      QuotientGroup.congr M N f (Subgroup.map_comap_eq_self_of_surjective f.surjective N)
    exact hA M ((hP eqv).mpr hN)
  exact ⟨hfwd e, hfwd e.symm⟩

/-- Isomorphism invariance of `Group.NoQuotientAdmitsEssentialRootSplitting`. -/
theorem noQuotientAdmitsEssentialRootSplitting_iff_of_mulEquiv {G H : Type u}
    [Group G] [Group H] (e : G ≃* H) :
    NoQuotientAdmitsEssentialRootSplitting G ↔ NoQuotientAdmitsEssentialRootSplitting H :=
  noQuotient_iff_of_mulEquiv (P := fun K _ ↦ AdmitsEssentialRootSplitting K)
    (fun f ↦ admitsEssentialRootSplitting_iff_of_mulEquiv f) e

/-- Isomorphism invariance of `Group.NoQuotientAdmitsAbelianSplitting`. -/
theorem noQuotientAdmitsAbelianSplitting_iff_of_mulEquiv {G H : Type u}
    [Group G] [Group H] (e : G ≃* H) :
    NoQuotientAdmitsAbelianSplitting G ↔ NoQuotientAdmitsAbelianSplitting H :=
  noQuotient_iff_of_mulEquiv (P := fun K _ ↦ IsAbelianSplitting K)
    (fun f ↦ isAbelianSplitting_iff_of_mulEquiv f) e

end RootSplitting

/-! ### 4. Concrete Positive and Negative Witnesses -/

section Witnesses

private lemma isPushoutSquare_coprod (A B : Type u) [Group A] [Group B] :
    Group.IsPushoutSquare.{u} (1 : PUnit.{u + 1} →* A) (1 : PUnit.{u + 1} →* B)
      (Monoid.Coprod.inl (M := A) (N := B)) (Monoid.Coprod.inr (M := A) (N := B)) := by
  refine ⟨by apply MonoidHom.ext; rintro ⟨⟩; simp, fun {K} _ f₁ f₂ _ ↦ ?_⟩
  refine ⟨Monoid.Coprod.lift f₁ f₂,
    ⟨Monoid.Coprod.lift_comp_inl f₁ f₂, Monoid.Coprod.lift_comp_inr f₁ f₂⟩,
    fun ψ ⟨h₁, h₂⟩ ↦ ?_⟩
  exact Monoid.Coprod.hom_ext (by rw [h₁, Monoid.Coprod.lift_comp_inl])
    (by rw [h₂, Monoid.Coprod.lift_comp_inr])

/-- The free product of two nontrivial groups is non-abelian. -/
theorem not_isMulCommutative_coprod {A B : Type u} [Group A] [Group B]
    [Nontrivial A] [Nontrivial B] : ¬ IsMulCommutative (Monoid.Coprod A B) := by
  have hne : ∀ {K : Type u} [Group K] [Nontrivial K],
      (1 : PUnit.{u + 1} →* K).range ≠ ⊤ := fun {K} _ _ htop ↦ by
    obtain ⟨x, hx⟩ := exists_ne (1 : K)
    have hxmem : x ∈ (1 : PUnit.{u + 1} →* K).range := htop ▸ Subgroup.mem_top x
    obtain ⟨⟨⟩, rfl⟩ := hxmem
    exact hx rfl
  have hsplit : IsAmalgamatedSplitting (Monoid.Coprod A B) A B PUnit.{u + 1}
      (1 : PUnit.{u + 1} →* A) (1 : PUnit.{u + 1} →* B)
      (Monoid.Coprod.inl (M := A) (N := B)) (Monoid.Coprod.inr (M := A) (N := B)) :=
    ⟨isPushoutSquare_coprod A B, Function.injective_of_subsingleton _,
      Function.injective_of_subsingleton _, hne, hne⟩
  exact hsplit.not_isMulCommutative

/-- Every abelian group is freely indecomposable. -/
theorem isFreelyIndecomposable_of_isMulCommutative (G : Type u) [Group G] [IsMulCommutative G] :
    IsFreelyIndecomposable G := by
  rintro ⟨A, B, _, _, hA, hB, ⟨e⟩⟩
  have hcomm : IsMulCommutative (Monoid.Coprod A B) := by
    refine ⟨⟨fun x y ↦ ?_⟩⟩
    obtain ⟨a, rfl⟩ := e.surjective x
    obtain ⟨b, rfl⟩ := e.surjective y
    rw [← map_mul, ← map_mul, IsMulCommutative.is_comm.comm a b]
  exact not_isMulCommutative_coprod (A := A) (B := B) hcomm

/-- Negative witness for free decomposability: `Multiplicative ℤ` is freely indecomposable. -/
theorem isFreelyIndecomposable_multiplicative_int :
    IsFreelyIndecomposable (Multiplicative ℤ) :=
  isFreelyIndecomposable_of_isMulCommutative (Multiplicative ℤ)

/-- Positive witness for free decomposability: `FreeGroup (Fin 2)` is freely decomposable,
being isomorphic to `Multiplicative ℤ * Multiplicative ℤ`. -/
theorem isFreelyDecomposable_freeGroup_fin_two :
    IsFreelyDecomposable (FreeGroup (Fin 2)) := by
  let g₀ : Multiplicative ℤ := Multiplicative.ofAdd (1 : ℤ)
  let φ : FreeGroup (Fin 2) →* Monoid.Coprod (Multiplicative ℤ) (Multiplicative ℤ) :=
    FreeGroup.lift fun i : Fin 2 ↦
      if i = 0 then Monoid.Coprod.inl g₀ else Monoid.Coprod.inr g₀
  let zToFree (i : Fin 2) : Multiplicative ℤ →* FreeGroup (Fin 2) :=
    zpowersHom (FreeGroup (Fin 2)) (FreeGroup.of i)
  let ψ : Monoid.Coprod (Multiplicative ℤ) (Multiplicative ℤ) →* FreeGroup (Fin 2) :=
    Monoid.Coprod.lift (zToFree 0) (zToFree 1)
  have hψφ : ψ.comp φ = MonoidHom.id (FreeGroup (Fin 2)) := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i <;> simp [φ, ψ, zToFree, g₀]
  have hφψ : φ.comp ψ = MonoidHom.id (Monoid.Coprod (Multiplicative ℤ) (Multiplicative ℤ)) := by
    apply Monoid.Coprod.hom_ext
    · apply MonoidHom.ext; intro n
      induction n using Multiplicative.rec with
      | ofAdd k =>
        change φ (FreeGroup.of (0 : Fin 2) ^ k) = Monoid.Coprod.inl (Multiplicative.ofAdd k)
        rw [map_zpow]
        have h0 : φ (FreeGroup.of (0 : Fin 2)) = Monoid.Coprod.inl g₀ := by simp [φ]
        rw [h0, ← map_zpow]
        congr 1; exact Multiplicative.toAdd.injective (by simp [g₀])
    · apply MonoidHom.ext; intro n
      induction n using Multiplicative.rec with
      | ofAdd k =>
        change φ (FreeGroup.of (1 : Fin 2) ^ k) = Monoid.Coprod.inr (Multiplicative.ofAdd k)
        rw [map_zpow]
        have h1 : φ (FreeGroup.of (1 : Fin 2)) = Monoid.Coprod.inr g₀ := by simp [φ]
        rw [h1, ← map_zpow]
        congr 1; exact Multiplicative.toAdd.injective (by simp [g₀])
  exact ⟨Multiplicative ℤ, Multiplicative ℤ, inferInstance, inferInstance,
    inferInstance, inferInstance, ⟨MonoidHom.toMulEquiv φ ψ hψφ hφψ⟩⟩

/-- No abelian group admits a root splitting. -/
theorem not_admitsRootSplitting_of_isMulCommutative (G : Type u) [Group G] [IsMulCommutative G] :
    ¬ AdmitsRootSplitting G := by
  rintro ⟨S⟩
  exact S.isAmalgamated.not_isMulCommutative inferInstance

/-- Negative witness: `Multiplicative ℤ` admits no root splitting. -/
theorem not_admitsRootSplitting_multiplicative_int :
    ¬ AdmitsRootSplitting (Multiplicative ℤ) :=
  not_admitsRootSplitting_of_isMulCommutative (Multiplicative ℤ)

/-- Positive witness for `Group.NoQuotientAdmitsEssentialRootSplitting`: no quotient of
`Multiplicative ℤ` admits an essential root splitting. -/
theorem noQuotientAdmitsEssentialRootSplitting_multiplicative_int :
    NoQuotientAdmitsEssentialRootSplitting (Multiplicative ℤ) := by
  intro N _ ⟨S, _⟩
  exact not_admitsRootSplitting_of_isMulCommutative (Multiplicative ℤ ⧸ N) ⟨S⟩

/-- Positive witness for `Group.AdmitsEssentialRootSplitting`: the squaring amalgam
$\mathbb{Z} \ast_{2\mathbb{Z}} \mathbb{Z}$ admits an essential root splitting of order $2$. -/
theorem exists_admitsEssentialRootSplitting_order_two :
    ∃ (G : Type) (_ : Group G) (S : RootSplitting G), S.IsEssential ∧ S.order = 2 := by
  let sq : Multiplicative ℤ →* Multiplicative ℤ := powMonoidHom 2
  have hsq_inj : Function.Injective sq := fun x y h ↦ by
    have h' := congrArg Multiplicative.toAdd h
    simp only [sq, powMonoidHom_apply, toAdd_pow, nsmul_eq_mul, Nat.cast_ofNat] at h'
    exact Multiplicative.toAdd.injective (by omega)
  have hsq_range : sq.range ≠ ⊤ := fun htop ↦ by
    have h1 : Multiplicative.ofAdd (1 : ℤ) ∈ sq.range := htop ▸ Subgroup.mem_top _
    obtain ⟨x, hx⟩ := h1
    have hx' := congrArg Multiplicative.toAdd hx
    simp only [sq, powMonoidHom_apply, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul,
      Nat.cast_ofNat] at hx'
    omega
  have hsq_index : sq.range.index = 2 := by
    let p : Multiplicative ℤ →* Multiplicative (ZMod 2) :=
      { toFun := fun x ↦ Multiplicative.ofAdd ((Multiplicative.toAdd x : ℤ) : ZMod 2)
        map_one' := by simp
        map_mul' := fun x y ↦ by simp }
    have hp_surj : Function.Surjective p := fun y ↦
      ⟨Multiplicative.ofAdd (ZMod.val (Multiplicative.toAdd y) : ℤ),
        Multiplicative.toAdd.injective (by simp [p])⟩
    have hp_ker : p.ker = sq.range := by
      ext x; rw [MonoidHom.mem_ker, MonoidHom.mem_range]; constructor
      · intro hx
        have h0 : ((Multiplicative.toAdd x : ℤ) : ZMod 2) = 0 := by
          simpa [p] using congrArg Multiplicative.toAdd hx
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
        obtain ⟨k, hk⟩ := h0
        refine ⟨Multiplicative.ofAdd k, Multiplicative.toAdd.injective ?_⟩
        simp only [sq, powMonoidHom_apply, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul,
          Nat.cast_ofNat, hk]
      · rintro ⟨y, rfl⟩
        apply Multiplicative.toAdd.injective
        change (((2 : ℕ) • Multiplicative.toAdd y : ℤ) : ZMod 2) = 0
        have h2 : (2 : ZMod 2) = 0 := by decide
        simp [h2]
    rw [← hp_ker, Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective p hp_surj).toEquiv,
      Nat.card_congr Multiplicative.toAdd]
    exact Nat.card_zmod 2
  have hfin : sq.range.FiniteIndex := ⟨by omega⟩
  let φ : ∀ b : Bool, Multiplicative ℤ →*
      Bool.rec (motive := fun _ ↦ Type) (Multiplicative ℤ) (Multiplicative ℤ) b :=
    Bool.rec (motive := fun b ↦ Multiplicative ℤ →*
      Bool.rec (motive := fun _ ↦ Type) (Multiplicative ℤ) (Multiplicative ℤ) b) sq sq
  let G := Monoid.PushoutI φ
  let S : RootSplitting G :=
    ⟨Multiplicative ℤ, Multiplicative ℤ, Multiplicative ℤ, sq, sq,
      Monoid.PushoutI.of
        (G := Bool.rec (motive := fun _ ↦ Type) (Multiplicative ℤ) (Multiplicative ℤ))
        (φ := φ) false,
      Monoid.PushoutI.of
        (G := Bool.rec (motive := fun _ ↦ Type) (Multiplicative ℤ) (Multiplicative ℤ))
        (φ := φ) true,
      ⟨Group.isPushoutSquare_pushoutI.{0} φ, hsq_inj, hsq_inj, hsq_range, hsq_range⟩,
      inferInstance, hfin⟩
  refine ⟨G, inferInstance, S, ?_, hsq_index⟩
  intro ⟨hff, _⟩
  obtain ⟨K, hKnontriv, hKbij⟩ := hff.exists_nontrivial_complement_of_ne_top hsq_range
  have hsq_nontriv : Nontrivial sq.range :=
    ⟨⟨1, sq.range.one_mem⟩, ⟨sq (Multiplicative.ofAdd 1), ⟨_, rfl⟩⟩, fun h ↦ by
      have h' := congrArg (Multiplicative.toAdd ∘ Subtype.val) h; simp [sq] at h'⟩
  exact isFreelyIndecomposable_multiplicative_int
    ⟨sq.range, K, inferInstance, inferInstance, hsq_nontriv, hKnontriv,
      ⟨(MulEquiv.ofBijective _ hKbij).symm⟩⟩

end Witnesses

end Group
