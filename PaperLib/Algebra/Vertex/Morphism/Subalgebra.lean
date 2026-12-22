module

public import PaperLib.Algebra.Vertex.Morphism.Basic
public import TauCeti.Algebra.Vertex.Commutative

/-!
# Vertex Subalgebras and Vertex Center of Formal Vertex Algebras

This module develops vertex subalgebras and the vertex center of formal vertex algebras
(`TauCeti.FormalVertexAxioms`) over an arbitrary commutative ring $R$:

- **Vertex subalgebras**: `PaperLib.Algebra.Vertex.FormalVertexAxioms.IsVertexSubalgebra` equips
  vacuum-containing mode-closed $R$-submodules with an induced formal vertex algebra structure
  (`PaperLib.Algebra.Vertex.FormalVertexAxioms.IsVertexSubalgebra.formalVertexAxioms`), canonical
  inclusion (`PaperLib.Algebra.Vertex.FormalVertexAxioms.IsVertexSubalgebra.subtypeHom`), and
  range corestriction (`PaperLib.Algebra.Vertex.FormalVertexHom.rangeRestrict`), together with
  closure under intersections, pullback, and pushforward.
- **Vertex center**: `PaperLib.Algebra.Vertex.FormalVertexAxioms.center` collects states with
  vanishing nonnegative modes, contains $\lvert 0 \rangle$, is $T$-invariant, contains all states
  whose nonnegative modes commute with $(-1)$-modes
  (`PaperLib.Algebra.Vertex.FormalVertexAxioms.mem_center_of_commute_ncoeff`), is preserved by
  equivalences, and equals $\top$ on `Derivation.formalVertexAxioms`.

## Main declarations

- `PaperLib.Algebra.Vertex.FormalVertexAxioms.IsVertexSubalgebra`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.not_isVertexSubalgebra_bot`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.IsVertexSubalgebra.formalVertexAxioms`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.IsVertexSubalgebra.subtypeHom`,
  `PaperLib.Algebra.Vertex.FormalVertexHom.rangeRestrict`,
  `PaperLib.Algebra.Vertex.FormalVertexEquiv.isVertexSubalgebra_map_iff`.
- `PaperLib.Algebra.Vertex.FormalVertexAxioms.center`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.vacuum_mem_center`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.translation_mem_center`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.mem_center_of_commute_ncoeff`,
  `PaperLib.Algebra.Vertex.FormalVertexEquiv.map_mem_center_iff`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.center_derivation_formalVertexAxioms`.

- section overview of vertex subalgebras and the vertex center
  of formal vertex algebras.
-
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.IsVertexSubalgebra`.
-
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.isVertexSubalgebra_def`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.isVertexSubalgebra_iff`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.isVertexSubalgebra_top`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.not_isVertexSubalgebra_bot`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.isVertexSubalgebra_sInf`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.isVertexSubalgebra_iInf`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.IsVertexSubalgebra.vacuum_mem`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.IsVertexSubalgebra.ncoeff_mem`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.IsVertexSubalgebra.translation_mem`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.IsVertexSubalgebra.inf`.
-
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.IsVertexSubalgebra.formalVertexAxioms`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.IsVertexSubalgebra.formalVertexAxioms_vacuum`,
  `IsVertexSubalgebra.coe_formalVertexAxioms_translation`,
  `IsVertexSubalgebra.coe_ncoeff_formalVertexAxioms_field_apply`,
  (`PaperLib.Algebra.Vertex.FormalVertexAxioms.IsVertexSubalgebra`),
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.IsVertexSubalgebra.subtypeHom`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.IsVertexSubalgebra.subtypeHom_def`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.IsVertexSubalgebra.subtypeHom_apply`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.IsVertexSubalgebra.subtypeHom_injective`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.IsVertexSubalgebra.range_subtypeHom`.
-
  `PaperLib.Algebra.Vertex.FormalVertexHom.isVertexSubalgebra_range`,
  `PaperLib.Algebra.Vertex.FormalVertexHom.isVertexSubalgebra_comap`,
  `PaperLib.Algebra.Vertex.FormalVertexHom.isVertexSubalgebra_map`,
  `PaperLib.Algebra.Vertex.FormalVertexHom.rangeRestrict`,
  `PaperLib.Algebra.Vertex.FormalVertexHom.rangeRestrict_def`,
  `PaperLib.Algebra.Vertex.FormalVertexHom.coe_rangeRestrict_apply`,
  `PaperLib.Algebra.Vertex.FormalVertexHom.rangeRestrict_surjective`,
  `PaperLib.Algebra.Vertex.FormalVertexHom.subtypeHom_comp_rangeRestrict`,
  `PaperLib.Algebra.Vertex.FormalVertexHom.ker_rangeRestrict`,
  `PaperLib.Algebra.Vertex.FormalVertexEquiv.isVertexSubalgebra_map_iff`.
-
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.center`.
-
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.center_def`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.mem_center_iff`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.vacuum_mem_center`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.translation_mem_center`,
  `PaperLib.Algebra.Vertex.FormalVertexEquiv.map_mem_center_iff`.
-
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.mem_center_of_commute_ncoeff`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.center_derivation_formalVertexAxioms`.

## References

- I. B. Frenkel, J. Lepowsky, and A. Meurman, *Vertex Operator Algebras and the Monster*,
  Academic Press, 1988, doi:10.1016/s0079-8169(08)x6136-7.
- C. Dong and J. Lepowsky, *Generalized Vertex Algebras and Relative Vertex Operators*,
  Birkhäuser, 1993, doi:10.1007/978-1-4612-0353-7.
- V. G. Kac, *Vertex Algebras for Beginners*, AMS University Lecture Series 10, 1998,
  doi:10.1090/ulect/010.
- E. Frenkel and D. Ben-Zvi, *Vertex Algebras and Algebraic Curves*, AMS Mathematical Surveys
  and Monographs 88, 2004, doi:10.1090/surv/088.
- J. Lepowsky and H. Li, *Introduction to Vertex Operator Algebras and Their Representations*,
  Birkhäuser, 2004, doi:10.1007/978-0-8176-8186-9.
-/

public section

noncomputable section

open scoped VertexOperator
open TauCeti VertexOperator

namespace PaperLib.Algebra.Vertex

namespace FormalVertexAxioms

/-! ### Vertex subalgebras -/

section Subalgebra

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- An $R$-submodule $S \le V$ is a vertex subalgebra of $A$ if it contains the vacuum vector
$\lvert 0 \rangle$ and is closed under all normalized field modes $a_{(n)} b$ ($n \in \mathbb{Z}$).
Invariance under $T$ is automatic from $T a = a_{(-2)} \lvert 0 \rangle$. -/
def IsVertexSubalgebra (A : FormalVertexAxioms R V) (S : Submodule R V) : Prop :=
  A.vacuum ∈ S ∧ ∀ ⦃a : V⦄, a ∈ S → ∀ ⦃b : V⦄, b ∈ S → ∀ n : ℤ, ((A.field a)[[n]]) b ∈ S

/-- Definitional unfolding of `PaperLib.Algebra.Vertex.FormalVertexAxioms.IsVertexSubalgebra`. -/
lemma isVertexSubalgebra_def (A : FormalVertexAxioms R V) (S : Submodule R V) :
    IsVertexSubalgebra A S =
      (A.vacuum ∈ S ∧ ∀ ⦃a : V⦄, a ∈ S → ∀ ⦃b : V⦄, b ∈ S → ∀ n : ℤ, ((A.field a)[[n]]) b ∈ S) :=
  by rfl

/-- Characterization of `PaperLib.Algebra.Vertex.FormalVertexAxioms.IsVertexSubalgebra` by vacuum
membership and mode closure. -/
@[grind =] theorem isVertexSubalgebra_iff {A : FormalVertexAxioms R V} {S : Submodule R V} :
    IsVertexSubalgebra A S ↔
      A.vacuum ∈ S ∧ ∀ ⦃a : V⦄, a ∈ S → ∀ ⦃b : V⦄, b ∈ S → ∀ n : ℤ, ((A.field a)[[n]]) b ∈ S :=
  Iff.rfl

/-- The full module $\top$ is a vertex subalgebra of every formal vertex algebra. -/
theorem isVertexSubalgebra_top (A : FormalVertexAxioms R V) :
    IsVertexSubalgebra A (⊤ : Submodule R V) :=
  ⟨trivial, fun _ _ _ _ _ ↦ trivial⟩

/-- On any nontrivial state space $V$, the zero submodule $\bot$ is not a vertex subalgebra of $A$:
$\lvert 0 \rangle \in \bot$ would force $\lvert 0 \rangle = 0$, contradicting
$a = a_{(-1)} \lvert 0 \rangle = 0$ for any nonzero $a \in V$. -/
theorem not_isVertexSubalgebra_bot [Nontrivial V] (A : FormalVertexAxioms R V) :
    ¬ IsVertexSubalgebra A ⊥ := by
  intro hbot
  obtain ⟨a, ha⟩ := exists_ne (0 : V)
  have hvac : A.vacuum = 0 := (Submodule.mem_bot R).mp hbot.1
  apply ha
  rw [← A.ncoeff_neg_one_field_apply_vacuum a, hvac, map_zero]

/-- Arbitrary intersections of vertex subalgebras are vertex subalgebras. -/
theorem isVertexSubalgebra_sInf {A : FormalVertexAxioms R V} {𝒜 : Set (Submodule R V)}
    (h𝒜 : ∀ S ∈ 𝒜, IsVertexSubalgebra A S) : IsVertexSubalgebra A (sInf 𝒜) :=
  ⟨Submodule.mem_sInf.mpr fun S hS ↦ (h𝒜 S hS).1,
    fun _ ha _ hb n ↦ Submodule.mem_sInf.mpr fun S hS ↦
      (h𝒜 S hS).2 (Submodule.mem_sInf.mp ha S hS) (Submodule.mem_sInf.mp hb S hS) n⟩

/-- Indexed intersections of vertex subalgebras are vertex subalgebras. -/
theorem isVertexSubalgebra_iInf {ι : Sort*} {A : FormalVertexAxioms R V}
    {S : ι → Submodule R V} (hS : ∀ i, IsVertexSubalgebra A (S i)) :
    IsVertexSubalgebra A (⨅ i, S i) := by
  refine ⟨?_, fun a ha b hb n ↦ ?_⟩
  · simp only [Submodule.mem_iInf]
    exact fun i ↦ (hS i).1
  · simp only [Submodule.mem_iInf] at ha hb ⊢
    exact fun i ↦ (hS i).2 (ha i) (hb i) n

namespace IsVertexSubalgebra

variable {A : FormalVertexAxioms R V} {S S₁ S₂ : Submodule R V}

/-- Every vertex subalgebra contains the vacuum vector $\lvert 0 \rangle$. -/
theorem vacuum_mem (hS : IsVertexSubalgebra A S) : A.vacuum ∈ S := hS.1

/-- A vertex subalgebra is closed under all normalized field modes $a_{(n)} b$. -/
theorem ncoeff_mem (hS : IsVertexSubalgebra A S) {a b : V} (ha : a ∈ S) (hb : b ∈ S) (n : ℤ) :
    ((A.field a)[[n]]) b ∈ S := hS.2 ha hb n

/-- Every vertex subalgebra is automatically invariant under the translation operator $T$, since
$T a = a_{(-2)} \lvert 0 \rangle$. -/
theorem translation_mem (hS : IsVertexSubalgebra A S) {a : V} (ha : a ∈ S) :
    A.translation a ∈ S := by
  rw [A.translation_apply]
  exact hS.ncoeff_mem ha hS.vacuum_mem (-2)

/-- Binary intersection of vertex subalgebras is a vertex subalgebra. -/
theorem inf (h₁ : IsVertexSubalgebra A S₁) (h₂ : IsVertexSubalgebra A S₂) :
    IsVertexSubalgebra A (S₁ ⊓ S₂) :=
  ⟨⟨h₁.vacuum_mem, h₂.vacuum_mem⟩,
    fun _ ha _ hb n ↦ ⟨h₁.ncoeff_mem ha.1 hb.1 n, h₂.ncoeff_mem ha.2 hb.2 n⟩⟩

private def subalgebraMode (hS : IsVertexSubalgebra A S) (a : S) (n : ℤ) : Module.End R S where
  toFun b := ⟨((A.field a.val)[[n]]) b.val, hS.ncoeff_mem a.property b.property n⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private def subalgebraFieldAux (hS : IsVertexSubalgebra A S) (a : S) : VertexOperator R S :=
  PaperLib.Algebra.Vertex.VertexOperator.ofNcoeff (subalgebraMode hS a) fun b ↦ by
    obtain ⟨N, hN⟩ := (A.field a.val).exists_forall_ncoeff_apply_eq_zero b.val
    exact ⟨N, fun n hn ↦ Subtype.ext (hN n hn)⟩

private def subalgebraFieldLinear (hS : IsVertexSubalgebra A S) : S →ₗ[R] VertexOperator R S where
  toFun := subalgebraFieldAux hS
  map_add' _ _ := ext_ncoeff fun _ ↦ LinearMap.ext fun _ ↦ Subtype.ext <| by
    simp [subalgebraFieldAux, subalgebraMode]
  map_smul' _ _ := ext_ncoeff fun _ ↦ LinearMap.ext fun _ ↦ Subtype.ext <| by
    simp [subalgebraFieldAux, subalgebraMode]

/-- The induced formal vertex algebra structure on a vertex subalgebra $S \le V$. -/
def formalVertexAxioms (hS : IsVertexSubalgebra A S) : FormalVertexAxioms R S :=
  PaperLib.Algebra.Vertex.FormalVertexAxioms.ofInjectiveLinearMap A
    S.subtype S.injective_subtype (subalgebraFieldLinear hS)
    ⟨A.vacuum, hS.vacuum_mem⟩
    { toFun := fun a ↦ ⟨A.translation a.val, hS.translation_mem a.property⟩
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
    (S.subtype_apply _)
    (fun a ↦ by
      rw [Submodule.subtype_apply, LinearMap.coe_mk, AddHom.coe_mk, Submodule.subtype_apply])
    fun a b n ↦ by
      rw [Submodule.subtype_apply, Submodule.subtype_apply, Submodule.subtype_apply]
      simp [subalgebraFieldLinear, subalgebraFieldAux, subalgebraMode]

/-- The vacuum vector of the induced vertex subalgebra structure is `⟨A.vacuum, hS.vacuum_mem⟩`. -/
@[simp, grind =] theorem formalVertexAxioms_vacuum (hS : IsVertexSubalgebra A S) :
    hS.formalVertexAxioms.vacuum = ⟨A.vacuum, hS.vacuum_mem⟩ := by
  simp [formalVertexAxioms]

/-- The translation operator of a vertex subalgebra agrees with `A.translation` after coercion. -/
@[simp, grind =] theorem coe_formalVertexAxioms_translation (hS : IsVertexSubalgebra A S) (a : S) :
    (hS.formalVertexAxioms.translation a : V) = A.translation a.val := by
  simp [formalVertexAxioms]

/-- Normalized field modes of a vertex subalgebra agree with those of $A$ after coercion. -/
@[simp, grind =] theorem coe_ncoeff_formalVertexAxioms_field_apply (hS : IsVertexSubalgebra A S)
    (a b : S) (n : ℤ) :
    (((hS.formalVertexAxioms.field a)[[n]]) b : V) = ((A.field a.val)[[n]]) b.val := by
  simp [formalVertexAxioms, subalgebraFieldLinear, subalgebraFieldAux, subalgebraMode]

/-- The canonical injective formal vertex algebra homomorphism from a vertex subalgebra $S$ into
the ambient formal vertex algebra $A$. -/
def subtypeHom (hS : IsVertexSubalgebra A S) : FormalVertexHom hS.formalVertexAxioms A where
  toLinearMap := S.subtype
  map_vacuum' := by simp
  map_ncoeff' a b n := hS.coe_ncoeff_formalVertexAxioms_field_apply a b n

/-- The underlying linear map of `hS.subtypeHom` is `S.subtype`. -/
lemma subtypeHom_def (hS : IsVertexSubalgebra A S) : hS.subtypeHom.toLinearMap = S.subtype := by rfl

/-- Applying `hS.subtypeHom` to an element of $S$ returns its coercion to $V$. -/
@[simp, grind =] theorem subtypeHom_apply (hS : IsVertexSubalgebra A S) (a : S) :
    hS.subtypeHom a = a.val := by rfl

/-- The inclusion homomorphism `subtypeHom` of a vertex subalgebra is injective. -/
theorem subtypeHom_injective (hS : IsVertexSubalgebra A S) :
    Function.Injective hS.subtypeHom := Subtype.coe_injective

/-- The range of `hS.subtypeHom` is the submodule $S$. -/
@[simp] theorem range_subtypeHom (hS : IsVertexSubalgebra A S) :
    LinearMap.range hS.subtypeHom.toLinearMap = S := S.range_subtype

end IsVertexSubalgebra

end Subalgebra

end FormalVertexAxioms

namespace FormalVertexHom

section Subalgebra

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  {A : FormalVertexAxioms R V} {B : FormalVertexAxioms R W}

/-- The range of any formal vertex algebra homomorphism is a vertex subalgebra of the codomain. -/
theorem isVertexSubalgebra_range (f : FormalVertexHom A B) :
    FormalVertexAxioms.IsVertexSubalgebra B (LinearMap.range f.toLinearMap) := by
  refine ⟨⟨A.vacuum, f.map_vacuum⟩, ?_⟩
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ n
  exact ⟨((A.field a)[[n]]) b, f.map_ncoeff a b n⟩

/-- The preimage of a vertex subalgebra under a formal vertex algebra homomorphism is a vertex
subalgebra. -/
theorem isVertexSubalgebra_comap (f : FormalVertexHom A B)
    {S : Submodule R W} (hS : FormalVertexAxioms.IsVertexSubalgebra B S) :
    FormalVertexAxioms.IsVertexSubalgebra A (S.comap f.toLinearMap) := by
  refine ⟨by simpa [Submodule.mem_comap] using hS.vacuum_mem, fun a ha b hb n ↦ ?_⟩
  simpa [Submodule.mem_comap] using hS.ncoeff_mem ha hb n

/-- Pushforward of a vertex subalgebra along a formal vertex algebra homomorphism is a vertex
subalgebra. -/
theorem isVertexSubalgebra_map (f : FormalVertexHom A B)
    {S : Submodule R V} (hS : FormalVertexAxioms.IsVertexSubalgebra A S) :
    FormalVertexAxioms.IsVertexSubalgebra B (S.map f.toLinearMap) := by
  refine ⟨⟨A.vacuum, hS.vacuum_mem, f.map_vacuum⟩, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ n
  exact ⟨((A.field a)[[n]]) b, hS.ncoeff_mem ha hb n, f.map_ncoeff a b n⟩

/-- Corestriction of a formal vertex algebra homomorphism $f : A \to B$ onto its image vertex
subalgebra. -/
def rangeRestrict (f : FormalVertexHom A B) :
    FormalVertexHom A (isVertexSubalgebra_range f).formalVertexAxioms where
  toLinearMap := f.toLinearMap.rangeRestrict
  map_vacuum' := Subtype.ext (by simp)
  map_ncoeff' a b n := Subtype.ext (by simp)

/-- The underlying linear map of `rangeRestrict f` is `f.toLinearMap.rangeRestrict`. -/
lemma rangeRestrict_def (f : FormalVertexHom A B) :
    (rangeRestrict f).toLinearMap = f.toLinearMap.rangeRestrict := by rfl

/-- Coercing `rangeRestrict f a` back to $W$ yields `f a`. -/
@[simp, grind =] theorem coe_rangeRestrict_apply
    (f : FormalVertexHom A B) (a : V) :
    (rangeRestrict f a : W) = f a := by rfl

/-- The range restriction of a formal vertex algebra homomorphism is surjective. -/
theorem rangeRestrict_surjective (f : FormalVertexHom A B) :
    Function.Surjective (rangeRestrict f) :=
  f.toLinearMap.surjective_rangeRestrict

/-- Composing `rangeRestrict f` with the image inclusion recovers `f`. -/
@[simp] theorem subtypeHom_comp_rangeRestrict
    (f : FormalVertexHom A B) :
    (isVertexSubalgebra_range f).subtypeHom.comp (rangeRestrict f) = f := by
  ext a; simp

/-- Range corestriction preserves the kernel of a formal vertex algebra homomorphism. -/
@[simp] theorem ker_rangeRestrict (f : FormalVertexHom A B) :
    LinearMap.ker (rangeRestrict f).toLinearMap = LinearMap.ker f.toLinearMap :=
  LinearMap.ker_rangeRestrict f.toLinearMap

end Subalgebra

end FormalVertexHom

namespace FormalVertexEquiv

section Subalgebra

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  {A : FormalVertexAxioms R V} {B : FormalVertexAxioms R W}

/-- Formal vertex algebra equivalences preserve and reflect vertex subalgebras under submodule
pushforward. -/
theorem isVertexSubalgebra_map_iff (e : FormalVertexEquiv A B)
    {S : Submodule R V} :
    FormalVertexAxioms.IsVertexSubalgebra B (S.map e.toLinearEquiv.toLinearMap) ↔
      FormalVertexAxioms.IsVertexSubalgebra A S := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hcomap := FormalVertexHom.isVertexSubalgebra_comap e.toFormalVertexHom h
    rw [FormalVertexEquiv.toFormalVertexHom_def,
      Submodule.comap_map_eq_of_injective e.injective] at hcomap
    exact hcomap
  · rw [← FormalVertexEquiv.toFormalVertexHom_def]
    exact FormalVertexHom.isVertexSubalgebra_map e.toFormalVertexHom h

end Subalgebra

end FormalVertexEquiv

namespace FormalVertexAxioms

/-! ### The vertex center -/

section Center

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- The vertex center of a formal vertex algebra $A$, defined as the $R$-submodule of states
$a \in V$ whose nonnegative modes vanish ($a_{(n)} = 0$ for all $n \ge 0$). -/
def center (A : FormalVertexAxioms R V) : Submodule R V where
  carrier := {a : V | ∀ n : ℤ, 0 ≤ n → (A.field a)[[n]] = 0}
  zero_mem' n _ := by simp
  add_mem' ha hb n hn := by simp [ha n hn, hb n hn]
  smul_mem' r a ha n hn := by simp [ha n hn]

/-- Definitional carrier of `PaperLib.Algebra.Vertex.FormalVertexAxioms.center`. -/
lemma center_def (A : FormalVertexAxioms R V) :
    (center A : Set V) = {a : V | ∀ n : ℤ, 0 ≤ n → (A.field a)[[n]] = 0} := by rfl

/-- Membership in `FormalVertexAxioms.center A` means all nonnegative normalized modes
$a_{(n)}$ ($n \ge 0$) vanish. -/
@[grind =] theorem mem_center_iff {A : FormalVertexAxioms R V} {a : V} :
    a ∈ center A ↔ ∀ n : ℤ, 0 ≤ n → (A.field a)[[n]] = 0 := by rfl

/-- The vacuum vector belongs to the vertex center of every formal vertex algebra. -/
theorem vacuum_mem_center (A : FormalVertexAxioms R V) : A.vacuum ∈ center A := by
  rw [mem_center_iff]
  intro n hn
  exact A.ncoeff_field_vacuum_of_ne (by omega)

/-- The vertex center is invariant under the translation operator $T$: for $n = 0$ the factor $-n$
in $(T a)_{(n)} = -n a_{(n-1)}$ vanishes, and for $n \ge 1$ we have $n - 1 \ge 0$. -/
theorem translation_mem_center (A : FormalVertexAxioms R V) {a : V} (ha : a ∈ center A) :
    A.translation a ∈ center A := by
  rw [mem_center_iff]
  intro n hn
  rw [A.ncoeff_field_translation]
  rcases hn.eq_or_lt with rfl | hpos
  · simp
  · rw [ha (n - 1) (by omega), smul_zero]

/-- If every nonnegative mode $a_{(n)}$ ($n \ge 0$) of $a \in V$ commutes with all $(-1)$-modes
$b_{(-1)}$, then $a$ lies in `FormalVertexAxioms.center A`: evaluating $[a_{(n)}, b_{(-1)}]$ on
$\lvert 0 \rangle$ and using creation $b_{(-1)} \lvert 0 \rangle = b$ alongside
$a_{(n)} \lvert 0 \rangle = 0$ forces $a_{(n)} b = 0$ for all $b$. -/
theorem mem_center_of_commute_ncoeff (A : FormalVertexAxioms R V) (a : V)
    (h : ∀ (b : V) (n : ℤ), 0 ≤ n → Commute ((A.field a)[[n]]) ((A.field b)[[-1]])) :
    a ∈ center A := by
  rw [mem_center_iff]
  intro n hn
  ext b
  calc
    ((A.field a)[[n]]) b = (((A.field a)[[n]] * (A.field b)[[-1]]) A.vacuum) := by
      rw [mul_apply_eq_comp, A.ncoeff_neg_one_field_apply_vacuum]
    _ = (((A.field b)[[-1]] * (A.field a)[[n]]) A.vacuum) := by rw [(h b n hn).eq]
    _ = 0 := by
      rw [mul_apply_eq_comp,
        A.ncoeff_field_apply_vacuum_of_nonneg a n hn, map_zero]

end Center

end FormalVertexAxioms

namespace FormalVertexEquiv

section Center

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- Equivalences of formal vertex algebras preserve and reflect membership in the vertex center. -/
theorem map_mem_center_iff {A : FormalVertexAxioms R V}
    {B : FormalVertexAxioms R W} (e : FormalVertexEquiv A B) {a : V} :
    e a ∈ FormalVertexAxioms.center B ↔ a ∈ FormalVertexAxioms.center A := by
  simp only [FormalVertexAxioms.mem_center_iff]
  refine ⟨fun h n hn ↦ ?_, fun h n hn ↦ ?_⟩
  · ext v
    apply EquivLike.injective e
    rw [e.map_ncoeff, h n hn, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  · ext w
    obtain ⟨v, rfl⟩ := EquivLike.surjective e w
    rw [← e.map_ncoeff, h n hn, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

end Center

end FormalVertexEquiv

namespace FormalVertexAxioms

section CenterDerivation

variable {R V : Type*} [CommRing R] [CommRing V] [Algebra R V] [Algebra ℚ V]

/-- For every differential commutative algebra $(V, D)$ over $\mathbb{Q}$, all nonnegative modes of
`Derivation.formalVertexAxioms D` vanish, so its vertex center is the entire algebra $\top$. -/
@[simp] theorem center_derivation_formalVertexAxioms (D : Derivation R V V) :
    center (Derivation.formalVertexAxioms D) = ⊤ := by
  rw [eq_top_iff]
  intro a _
  rw [mem_center_iff]
  intro n hn
  exact D.ncoeff_formalVertexAxioms_field_of_nonneg a hn

end CenterDerivation

end FormalVertexAxioms

end PaperLib.Algebra.Vertex
