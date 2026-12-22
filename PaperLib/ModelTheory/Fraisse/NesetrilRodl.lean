module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.ModelTheory.LanguageMap

import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Data.Finset.Sort

/-!
# The Unrestricted Relational Nešetřil–Rödl Theorem

This module formalizes the unrestricted relational Nešetřil–Rödl theorem in Lean with standard
axioms directly on
Mathlib's `FirstOrder.Language` (`[L.IsRelational]`) for arbitrary relational languages `L`
(without any finiteness or countability restriction on the signature).

Given a distinguished binary relation symbol `lt : L.Relations 2`, we work with finite relational
`L`-structures whose interpretation of `lt` is a strict linear order (`IsLinearlyOrderedRel`),
prove the **Partite Lemma** via Mathlib's Hales–Jewett theorem
(`Combinatorics.Line.exists_mono_in_high_dimension`), assemble the **Partite Construction** via
uniform hypergraph Ramsey numbers (`Finset.exists_isHypergraphRamsey`), and linearly extend the
acyclic order on the final partite picture to obtain the full structural Ramsey theorem.

## Main declarations

- `PaperLib.FirstOrder.Language.IsLinearlyOrderedRel`: predicate stating that a binary relation
  symbol `lt : L.Relations 2` is interpreted as a strict total order on an `L`-structure.
- `PaperLib.FirstOrder.Language.RelPartitionArrow`: structural Ramsey partition arrow `γ → (β)^α_r`
  for `FirstOrder.Language.Embedding`s and `Fin r`-colorings, stated via constancy on
  `g ∘ Emb(α, β)` so that empty `α ↪[L] β` and `r = 0` hold cleanly without auxiliary nonemptiness
  guards, together with functoriality, equivalence invariance, and reduct/`LEquiv` transfer
  (`relPartitionArrow_reduct_iff_of_surjective`, `relPartitionArrow_lequiv_iff`).
- `PaperLib.FirstOrder.Language.exists_relational_partite_lemma`: the Partite Lemma for finite
  relational `L`-structures, producing an amalgamated partite structure `D` with an `lt`-preserving
  projection to `A` and copies of `B` via combinatorial lines.
- `PaperLib.FirstOrder.Language.nesetrilRodl_relational`: the unrestricted relational
  Nešetřil–Rödl theorem, producing a finite `lt`-linearly ordered `L`-structure `C : Type`
  witnessing `RelPartitionArrow L A B C r`.
- `PaperLib.FirstOrder.Language.nesetrilRodl_relational_univ`: universe-polymorphic version
  returning `C : Type w`.
-/

public section

universe u v u' v' w w₁ w₂ w₃ w₄ w₅ w₆

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder _root_.FirstOrder.Language _root_.FirstOrder.Language.Structure

/-! ### 1. Ordered Relational Structures and Partition Arrows -/

section Defs

/-- A binary relation symbol `lt : L.Relations 2` linearly orders an `L`-structure `M` if its
interpretation `fun x y ↦ RelMap lt ![x, y]` is a strict total order on `M`. -/
@[expose]
def IsLinearlyOrderedRel {L : Language.{u, v}} (lt : L.Relations 2) (M : Type w)
    [L.Structure M] : Prop :=
  IsStrictTotalOrder M (fun x y ↦ RelMap lt ![x, y])

/-- Definitional equality for `PaperLib.FirstOrder.Language.IsLinearlyOrderedRel`. -/
lemma isLinearlyOrderedRel_def {L : Language.{u, v}} (lt : L.Relations 2) (M : Type w)
    [L.Structure M] :
    IsLinearlyOrderedRel lt M = IsStrictTotalOrder M (fun x y ↦ RelMap lt ![x, y]) :=
  rfl

/-- Characterization of `IsLinearlyOrderedRel` by irreflexivity, transitivity, and comparability
of distinct elements. -/
@[grind =]
lemma isLinearlyOrderedRel_iff {L : Language.{u, v}} {lt : L.Relations 2} {M : Type w}
    [L.Structure M] :
    IsLinearlyOrderedRel lt M ↔
      (∀ x : M, ¬ RelMap lt ![x, x]) ∧
      (∀ x y z : M, RelMap lt ![x, y] → RelMap lt ![y, z] → RelMap lt ![x, z]) ∧
      (∀ x y : M, x ≠ y → RelMap lt ![x, y] ∨ RelMap lt ![y, x]) := by
  rw [isLinearlyOrderedRel_def]
  constructor
  · intro h
    refine ⟨fun x ↦ h.irrefl x, fun x y z hxy hyz ↦ h.trans x y z hxy hyz, fun x y hxy ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    exact hxy (h.trichotomous x y hnot.1 hnot.2)
  · rintro ⟨hirr, htr, htot⟩
    exact
      { irrefl := hirr
        trans := htr
        trichotomous := fun x y hxy hyx ↦ by
          by_contra hne
          rcases htot x y hne with h | h
          · exact hxy h
          · exact hyx h }

/-- Irreflexivity of the distinguished order relation under `IsLinearlyOrderedRel`. -/
lemma IsLinearlyOrderedRel.irrefl {L : Language.{u, v}} {lt : L.Relations 2} {M : Type w}
    [L.Structure M] (hM : IsLinearlyOrderedRel lt M) (x : M) :
    ¬ RelMap lt ![x, x] :=
  (isLinearlyOrderedRel_iff.mp hM).1 x

/-- Transitivity of the distinguished order relation under `IsLinearlyOrderedRel`. -/
lemma IsLinearlyOrderedRel.trans {L : Language.{u, v}} {lt : L.Relations 2} {M : Type w}
    [L.Structure M] (hM : IsLinearlyOrderedRel lt M) {x y z : M}
    (hxy : RelMap lt ![x, y]) (hyz : RelMap lt ![y, z]) :
    RelMap lt ![x, z] :=
  (isLinearlyOrderedRel_iff.mp hM).2.1 x y z hxy hyz

/-- Asymmetry of the distinguished order relation under `IsLinearlyOrderedRel`. -/
lemma IsLinearlyOrderedRel.asymm {L : Language.{u, v}} {lt : L.Relations 2} {M : Type w}
    [L.Structure M] (hM : IsLinearlyOrderedRel lt M) {x y : M}
    (hxy : RelMap lt ![x, y]) : ¬ RelMap lt ![y, x] :=
  fun hyx ↦ hM.irrefl x (hM.trans hxy hyx)

/-- Trichotomy of the distinguished order relation under `IsLinearlyOrderedRel`. -/
lemma IsLinearlyOrderedRel.trichotomous {L : Language.{u, v}} {lt : L.Relations 2} {M : Type w}
    [L.Structure M] (hM : IsLinearlyOrderedRel lt M) (x y : M) :
    RelMap lt ![x, y] ∨ x = y ∨ RelMap lt ![y, x] := by
  by_cases hxy : x = y
  · exact Or.inr (Or.inl hxy)
  · rcases (isLinearlyOrderedRel_iff.mp hM).2.2 x y hxy with hlt | hgt
    · exact Or.inl hlt
    · exact Or.inr (Or.inr hgt)

private lemma map_rel_pair {L : Language.{u, v}} {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] {F : Type*} [FunLike F M N] [StrongHomClass L F M N]
    (f : F) (R : L.Relations 2) (x y : M) :
    RelMap R ![f x, f y] ↔ RelMap R ![x, y] := by
  have hcomp : f ∘ ![x, y] = ![f x, f y] := by
    funext i
    fin_cases i <;> rfl
  rw [← hcomp]
  exact StrongHomClass.map_rel f R ![x, y]

/-- `IsLinearlyOrderedRel` pulls back along any `L`-embedding. -/
theorem IsLinearlyOrderedRel.of_embedding {L : Language.{u, v}} {lt : L.Relations 2}
    {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N]
    (f : M ↪[L] N) (hN : IsLinearlyOrderedRel lt N) :
    IsLinearlyOrderedRel lt M := by
  rw [isLinearlyOrderedRel_iff]
  refine ⟨fun x h ↦ hN.irrefl (f x) ((map_rel_pair f lt x x).mpr h),
    fun x y z hxy hyz ↦ (map_rel_pair f lt x z).mp
      (hN.trans ((map_rel_pair f lt x y).mpr hxy) ((map_rel_pair f lt y z).mpr hyz)),
    fun x y hxy ↦ ?_⟩
  rcases (isLinearlyOrderedRel_iff.mp hN).2.2 (f x) (f y) (fun h ↦ hxy (f.injective h)) with
    hlt | hgt
  · exact Or.inl ((map_rel_pair f lt x y).mp hlt)
  · exact Or.inr ((map_rel_pair f lt y x).mp hgt)

/-- `IsLinearlyOrderedRel` is invariant under `L`-equivalences. -/
theorem IsLinearlyOrderedRel.equiv_iff {L : Language.{u, v}} {lt : L.Relations 2}
    {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    IsLinearlyOrderedRel lt M ↔ IsLinearlyOrderedRel lt N :=
  ⟨fun hM ↦ hM.of_embedding e.symm.toEmbedding, fun hN ↦ hN.of_embedding e.toEmbedding⟩

/-- `IsLinearlyOrderedRel` commutes with reducts along language homomorphisms. -/
theorem isLinearlyOrderedRel_reduct_iff {L' : Language.{u', v'}} {L : Language.{u, v}}
    (ϕ : L' →ᴸ L) (lt : L'.Relations 2) (M : Type w) [L.Structure M] :
    @IsLinearlyOrderedRel L' lt M (ϕ.reduct M) ↔ IsLinearlyOrderedRel (ϕ.onRelation lt) M :=
  Iff.rfl

/-- Structural Ramsey partition arrow `γ → (β)^α_r` for first-order embeddings: every
`Fin r`-coloring of `α ↪[L] γ` admits an embedding `g : β ↪[L] γ` that is constant on
`{g.comp f | f : α ↪[L] β}`. -/
@[expose]
def RelPartitionArrow (L : Language.{u, v}) (α : Type w₁) (β : Type w₂) (γ : Type w₃)
    [L.Structure α] [L.Structure β] [L.Structure γ] (r : ℕ) : Prop :=
  ∀ χ : (α ↪[L] γ) → Fin r,
    ∃ g : β ↪[L] γ, ∀ f₁ f₂ : α ↪[L] β, χ (g.comp f₁) = χ (g.comp f₂)

/-- Definitional equality for `PaperLib.FirstOrder.Language.RelPartitionArrow`. -/
lemma relPartitionArrow_def (L : Language.{u, v}) (α : Type w₁) (β : Type w₂) (γ : Type w₃)
    [L.Structure α] [L.Structure β] [L.Structure γ] (r : ℕ) :
    RelPartitionArrow L α β γ r =
      (∀ χ : (α ↪[L] γ) → Fin r,
        ∃ g : β ↪[L] γ, ∀ f₁ f₂ : α ↪[L] β, χ (g.comp f₁) = χ (g.comp f₂)) :=
  rfl

/-- Unfolding characterization of `PaperLib.FirstOrder.Language.RelPartitionArrow`. -/
@[grind =]
lemma relPartitionArrow_iff {L : Language.{u, v}} {α : Type w₁} {β : Type w₂} {γ : Type w₃}
    [L.Structure α] [L.Structure β] [L.Structure γ] {r : ℕ} :
    RelPartitionArrow L α β γ r ↔
      ∀ χ : (α ↪[L] γ) → Fin r,
        ∃ g : β ↪[L] γ, ∀ f₁ f₂ : α ↪[L] β, χ (g.comp f₁) = χ (g.comp f₂) :=
  Iff.rfl

/-- When `α ↪[L] β` is nonempty, `RelPartitionArrow L α β γ r` is equivalent to the existence of a
color `c : Fin r` shared by all compositions `g.comp f`. -/
theorem relPartitionArrow_iff_exists_color {L : Language.{u, v}} {α : Type w₁} {β : Type w₂}
    {γ : Type w₃} [L.Structure α] [L.Structure β] [L.Structure γ] [h : Nonempty (α ↪[L] β)]
    {r : ℕ} :
    RelPartitionArrow L α β γ r ↔
      ∀ χ : (α ↪[L] γ) → Fin r,
        ∃ (g : β ↪[L] γ) (c : Fin r), ∀ f : α ↪[L] β, χ (g.comp f) = c := by
  rw [relPartitionArrow_iff]
  refine forall_congr' fun χ ↦ exists_congr fun g ↦ ⟨fun hg ↦ ?_, fun ⟨c, hc⟩ f₁ f₂ ↦ ?_⟩
  · obtain ⟨f₀⟩ := h
    exact ⟨χ (g.comp f₀), fun f ↦ hg f f₀⟩
  · rw [hc f₁, hc f₂]

/-- If there is no embedding `α ↪[L] β` and there is at least one embedding `β ↪[L] γ`, then
`RelPartitionArrow L α β γ r` holds vacuously for every `r`. -/
theorem relPartitionArrow_of_isEmpty {L : Language.{u, v}} {α : Type w₁} {β : Type w₂}
    {γ : Type w₃} [L.Structure α] [L.Structure β] [L.Structure γ]
    [hαβ : IsEmpty (α ↪[L] β)] (hβγ : Nonempty (β ↪[L] γ)) (r : ℕ) :
    RelPartitionArrow L α β γ r := by
  rw [relPartitionArrow_iff]
  intro _
  obtain ⟨g⟩ := hβγ
  exact ⟨g, fun f₁ ↦ (hαβ.false f₁).elim⟩

/-- For `r = 0`, `RelPartitionArrow L α β γ 0` holds whenever `β ↪[L] γ` is nonempty. -/
theorem relPartitionArrow_zero {L : Language.{u, v}} {α : Type w₁} {β : Type w₂} {γ : Type w₃}
    [L.Structure α] [L.Structure β] [L.Structure γ] (hβγ : Nonempty (β ↪[L] γ)) :
    RelPartitionArrow L α β γ 0 := by
  rw [relPartitionArrow_iff]
  intro χ
  obtain ⟨g⟩ := hβγ
  exact ⟨g, fun f₁ _ ↦ (χ (g.comp f₁)).elim0⟩

/-- Upward functoriality of `RelPartitionArrow` in the host structure `γ`. -/
theorem RelPartitionArrow.of_embedding_right {L : Language.{u, v}} {α : Type w₁} {β : Type w₂}
    {γ : Type w₃} {δ : Type w₄} [L.Structure α] [L.Structure β] [L.Structure γ] [L.Structure δ]
    {r : ℕ} (e : γ ↪[L] δ) (h : RelPartitionArrow L α β γ r) :
    RelPartitionArrow L α β δ r := by
  rw [relPartitionArrow_iff] at h ⊢
  intro χ
  obtain ⟨g, hg⟩ := h (fun f ↦ χ (e.comp f))
  refine ⟨e.comp g, fun f₁ f₂ ↦ ?_⟩
  simpa [Embedding.comp_assoc] using hg f₁ f₂

/-- Downward functoriality of `RelPartitionArrow` in the target structure `β`. -/
theorem RelPartitionArrow.of_embedding_left {L : Language.{u, v}} {α : Type w₁} {β' : Type w₂}
    {β : Type w₃} {γ : Type w₄} [L.Structure α] [L.Structure β'] [L.Structure β] [L.Structure γ]
    {r : ℕ} (e : β' ↪[L] β) (h : RelPartitionArrow L α β γ r) :
    RelPartitionArrow L α β' γ r := by
  rw [relPartitionArrow_iff] at h ⊢
  intro χ
  obtain ⟨g, hg⟩ := h χ
  refine ⟨g.comp e, fun f₁ f₂ ↦ ?_⟩
  simpa [Embedding.comp_assoc] using hg (e.comp f₁) (e.comp f₂)

/-- Monotonicity of `RelPartitionArrow` with respect to decreasing the number of colors. -/
theorem RelPartitionArrow.mono_colors {L : Language.{u, v}} {α : Type w₁} {β : Type w₂}
    {γ : Type w₃} [L.Structure α] [L.Structure β] [L.Structure γ] {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) (h : RelPartitionArrow L α β γ r₂) :
    RelPartitionArrow L α β γ r₁ := by
  rw [relPartitionArrow_iff] at h ⊢
  intro χ
  obtain ⟨g, hg⟩ := h (fun f ↦ Fin.castLE hr (χ f))
  exact ⟨g, fun f₁ f₂ ↦ Fin.castLE_injective hr (hg f₁ f₂)⟩

/-- Universe-polymorphic invariance of `RelPartitionArrow` under `L`-equivalences on all three
structures. -/
theorem RelPartitionArrow.of_equiv {L : Language.{u, v}}
    {α : Type w₁} {β : Type w₂} {γ : Type w₃}
    {α' : Type w₄} {β' : Type w₅} {γ' : Type w₆}
    [L.Structure α] [L.Structure β] [L.Structure γ]
    [L.Structure α'] [L.Structure β'] [L.Structure γ']
    {r : ℕ} (eα : α ≃[L] α') (eβ : β ≃[L] β') (eγ : γ ≃[L] γ')
    (h : RelPartitionArrow L α β γ r) :
    RelPartitionArrow L α' β' γ' r := by
  rw [relPartitionArrow_iff] at h ⊢
  intro χ
  obtain ⟨g, hg⟩ := h (fun f ↦ χ ((eγ.toEmbedding.comp f).comp eα.symm.toEmbedding))
  refine ⟨(eγ.toEmbedding.comp g).comp eβ.symm.toEmbedding, fun f₁ f₂ ↦ ?_⟩
  have h1 :
      ((eγ.toEmbedding.comp g).comp eβ.symm.toEmbedding).comp f₁ =
        (eγ.toEmbedding.comp (g.comp ((eβ.symm.toEmbedding.comp f₁).comp eα.toEmbedding))).comp
          eα.symm.toEmbedding := by
    ext x; simp
  have h2 :
      ((eγ.toEmbedding.comp g).comp eβ.symm.toEmbedding).comp f₂ =
        (eγ.toEmbedding.comp (g.comp ((eβ.symm.toEmbedding.comp f₂).comp eα.toEmbedding))).comp
          eα.symm.toEmbedding := by
    ext x; simp
  rw [h1, h2]
  exact hg ((eβ.symm.toEmbedding.comp f₁).comp eα.toEmbedding)
    ((eβ.symm.toEmbedding.comp f₂).comp eα.toEmbedding)

/-- Universe-polymorphic equivalence of `RelPartitionArrow` under `L`-equivalences. -/
theorem relPartitionArrow_congr {L : Language.{u, v}}
    {α : Type w₁} {β : Type w₂} {γ : Type w₃}
    {α' : Type w₄} {β' : Type w₅} {γ' : Type w₆}
    [L.Structure α] [L.Structure β] [L.Structure γ]
    [L.Structure α'] [L.Structure β'] [L.Structure γ']
    {r : ℕ} (eα : α ≃[L] α') (eβ : β ≃[L] β') (eγ : γ ≃[L] γ') :
    RelPartitionArrow L α β γ r ↔ RelPartitionArrow L α' β' γ' r :=
  ⟨RelPartitionArrow.of_equiv eα eβ eγ, RelPartitionArrow.of_equiv eα.symm eβ.symm eγ.symm⟩

private def toReductEmb {L' : Language.{u', v'}} {L : Language.{u, v}} [L'.IsRelational]
    (ϕ : L' →ᴸ L) {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N]
    (f : M ↪[L] N) : @Embedding L' M N (ϕ.reduct M) (ϕ.reduct N) :=
  let _ := ϕ.reduct M
  let _ := ϕ.reduct N
  { toFun := f, inj' := f.injective, map_fun' := fun {_} fn ↦ isEmptyElim fn
    map_rel' := fun {_} R x ↦ f.map_rel (ϕ.onRelation R) x }

private def ofReductEmb {L' : Language.{u', v'}} {L : Language.{u, v}} [L.IsRelational]
    (ϕ : L' →ᴸ L) (hsurj : ∀ {n : ℕ}, Function.Surjective (@ϕ.onRelation n))
    {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N]
    (f : @Embedding L' M N (ϕ.reduct M) (ϕ.reduct N)) : M ↪[L] N :=
  { toFun := f, inj' := @Embedding.injective L' M N (ϕ.reduct M) (ϕ.reduct N) f
    map_fun' := fun {_} fn ↦ isEmptyElim fn
    map_rel' := fun {_} R x ↦ by
      obtain ⟨R', rfl⟩ := hsurj R
      exact @Embedding.map_rel L' M N (ϕ.reduct M) (ϕ.reduct N) f _ R' x }

/-- Invariance of `RelPartitionArrow` under reducts along a relation-surjective language
homomorphism between relational languages. -/
theorem relPartitionArrow_reduct_iff_of_surjective {L' : Language.{u', v'}} {L : Language.{u, v}}
    [L'.IsRelational] [L.IsRelational] (ϕ : L' →ᴸ L)
    (hsurj : ∀ {n : ℕ}, Function.Surjective (@ϕ.onRelation n))
    {α : Type w₁} {β : Type w₂} {γ : Type w₃}
    [L.Structure α] [L.Structure β] [L.Structure γ] {r : ℕ} :
    @RelPartitionArrow L' α β γ (ϕ.reduct α) (ϕ.reduct β) (ϕ.reduct γ) r ↔
      RelPartitionArrow L α β γ r := by
  rw [@relPartitionArrow_iff L' α β γ (ϕ.reduct α) (ϕ.reduct β) (ϕ.reduct γ) r,
    relPartitionArrow_iff]
  constructor
  · intro h χ
    obtain ⟨g, hg⟩ := h (fun f ↦ χ (ofReductEmb ϕ hsurj f))
    refine ⟨ofReductEmb ϕ hsurj g, fun f₁ f₂ ↦ ?_⟩
    exact hg (toReductEmb ϕ f₁) (toReductEmb ϕ f₂)
  · intro h χ
    obtain ⟨g, hg⟩ := h (fun f ↦ χ (toReductEmb ϕ f))
    refine ⟨toReductEmb ϕ g, fun f₁ f₂ ↦ ?_⟩
    exact hg (ofReductEmb ϕ hsurj f₁) (ofReductEmb ϕ hsurj f₂)

/-- Invariance of `RelPartitionArrow` under reducts along a language equivalence `L' ≃ᴸ L`
between relational languages. -/
theorem relPartitionArrow_lequiv_iff {L' : Language.{u', v'}} {L : Language.{u, v}}
    [L'.IsRelational] [L.IsRelational] (ϕ : L' ≃ᴸ L)
    {α : Type w₁} {β : Type w₂} {γ : Type w₃}
    [L.Structure α] [L.Structure β] [L.Structure γ] {r : ℕ} :
    @RelPartitionArrow L' α β γ (ϕ.toLHom.reduct α) (ϕ.toLHom.reduct β) (ϕ.toLHom.reduct γ) r ↔
      RelPartitionArrow L α β γ r :=
  relPartitionArrow_reduct_iff_of_surjective ϕ.toLHom fun {n} R ↦
    ⟨ϕ.invLHom.onRelation R, by
      have h := congrArg (fun ψ : L →ᴸ L ↦ ψ.onRelation R) ϕ.right_inv
      simpa using h⟩

end Defs

/-! ### 2. The Partite Lemma for Relational Structures -/

section PartiteLemma

private lemma fun_fin2_eq {α : Type*} (x : Fin 2 → α) : x = ![x 0, x 1] := by
  funext i
  fin_cases i <;> rfl

private lemma partite_phi_rel_iff {L : Language.{u, v}} {A B ι : Type}
    [L.Structure A] [L.Structure B] (π : B → A)
    {InImg : B → Prop} [DecidablePred InImg]
    (l : Combinatorics.Line {t : A ↪[L] B // ∀ a, π (t a) = a} ι)
    {n : ℕ} (R : L.Relations n) (y : Fin n → B) :
    let T := {t : A ↪[L] B // ∀ a, π (t a) = a}
    let D := (A × (ι → B)) ⊕ (Combinatorics.Line T ι × {b : B // ¬ InImg b})
    let eFun (w : ι → T) (a : A) : D := Sum.inl (a, fun i ↦ (w i).val a)
    let φFun (m : Combinatorics.Line T ι) (b : B) : D :=
      if h : InImg b then
        Sum.inl (π b, fun i ↦ match m.idxFun i with | none => b | some s => s.val (π b))
      else Sum.inr (m, ⟨b, h⟩)
    ((∃ (l' : Combinatorics.Line T ι) (y' : Fin n → B),
        RelMap R y' ∧ φFun l ∘ y = φFun l' ∘ y') ∨
      (∃ (w : ι → T) (a : Fin n → A), RelMap R a ∧ φFun l ∘ y = eFun w ∘ a)) ↔
    RelMap R y := by
  intro T D eFun φFun
  have hφ_inj : ∀ m : Combinatorics.Line T ι, Function.Injective (φFun m) := by
    intro m b₁ b₂ h
    by_cases h₁ : InImg b₁ <;> by_cases h₂ : InImg b₂
    · simp only [φFun, h₁, h₂, dite_true] at h
      obtain ⟨i₀, hi₀⟩ := m.proper
      simpa [hi₀] using congrFun (Prod.mk.inj (Sum.inl.inj h)).2 i₀
    · simp [φFun, h₁, h₂] at h
    · simp [φFun, h₁, h₂] at h
    · simp only [φFun, h₁, h₂, dite_false] at h
      exact congrArg Subtype.val (Prod.mk.inj (Sum.inr.inj h)).2
  refine ⟨?_, fun hy ↦ Or.inl ⟨l, y, hy, rfl⟩⟩
  rintro (⟨l', y', hy', hEq⟩ | ⟨w, a, ha, hEq⟩)
  · by_cases hnot : ∃ k : Fin n, ¬ InImg (y k)
    · obtain ⟨k, hk⟩ := hnot
      have hkEq := congrFun hEq k
      simp only [Function.comp_apply, φFun, hk, dite_false] at hkEq
      by_cases hk' : InImg (y' k)
      · simp [hk'] at hkEq
      · simp only [hk', dite_false] at hkEq
        obtain rfl : l = l' := (Prod.mk.inj (Sum.inr.inj hkEq)).1
        have hyEq : y = y' := funext fun j ↦ hφ_inj l (congrFun hEq j)
        exact hyEq ▸ hy'
    · push Not at hnot
      have hnot' : ∀ k : Fin n, InImg (y' k) := fun k ↦ by
        by_contra hk'
        have hkEq := congrFun hEq k
        simp [φFun, hnot k, hk'] at hkEq
      have hπEq : ∀ k : Fin n, π (y k) = π (y' k) := fun k ↦ by
        have hkEq := congrFun hEq k
        simp only [Function.comp_apply, φFun, hnot k, hnot' k, dite_true] at hkEq
        exact (Prod.mk.inj (Sum.inl.inj hkEq)).1
      have hcoord : ∀ (k : Fin n) (i : ι),
          (match l.idxFun i with | none => y k | some s => s.val (π (y k))) =
          (match l'.idxFun i with | none => y' k | some s => s.val (π (y' k))) := fun k i ↦ by
        have hkEq := congrFun hEq k
        simp only [Function.comp_apply, φFun, hnot k, hnot' k, dite_true] at hkEq
        have hi := congrFun (Prod.mk.inj (Sum.inl.inj hkEq)).2 i
        cases hli : l.idxFun i <;> cases hli' : l'.idxFun i <;> simpa [hli, hli'] using hi
      by_cases hshared : ∃ i₀ : ι, l.idxFun i₀ = none ∧ l'.idxFun i₀ = none
      · obtain ⟨i₀, hi₀, hi₀'⟩ := hshared
        have hyEq : y = y' := funext fun k ↦ by simpa [hi₀, hi₀'] using hcoord k i₀
        exact hyEq ▸ hy'
      · obtain ⟨i₀, hi₀⟩ := l.proper
        obtain ⟨i₁, hi₁⟩ := l'.proper
        obtain ⟨s', hs'⟩ := Option.ne_none_iff_exists'.mp fun h ↦ hshared ⟨i₀, hi₀, h⟩
        obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp fun h ↦ hshared ⟨i₁, h, hi₁⟩
        have hy_eq : y = s'.val ∘ (π ∘ y) := funext fun k ↦ by
          simpa [hi₀, hs', hπEq k] using hcoord k i₀
        have hy'_eq : y' = s.val ∘ (π ∘ y) := funext fun k ↦ by
          simpa [hi₁, hs] using (hcoord k i₁).symm
        rw [hy'_eq, s.val.map_rel] at hy'
        rw [hy_eq, s'.val.map_rel]
        exact hy'
  · obtain ⟨i₀, hi₀⟩ := l.proper
    have hy_eq : y = (w i₀).val ∘ a := funext fun k ↦ by
      have hkEq := congrFun hEq k
      by_cases hk : InImg (y k)
      · simp only [Function.comp_apply, φFun, eFun, hk, dite_true] at hkEq
        simpa [hi₀] using congrFun (Prod.mk.inj (Sum.inl.inj hkEq)).2 i₀
      · simp [φFun, eFun, hk] at hkEq
    rw [hy_eq, (w i₀).val.map_rel]
    exact ha

private lemma partite_e_rel_iff {L : Language.{u, v}} {A B ι : Type}
    [L.Structure A] [L.Structure B] (π : B → A)
    {InImg : B → Prop} [DecidablePred InImg]
    (w : ι → {t : A ↪[L] B // ∀ a, π (t a) = a})
    {n : ℕ} (R : L.Relations n) (a : Fin n → A) :
    let T := {t : A ↪[L] B // ∀ a, π (t a) = a}
    let D := (A × (ι → B)) ⊕ (Combinatorics.Line T ι × {b : B // ¬ InImg b})
    let eFun (v : ι → T) (x : A) : D := Sum.inl (x, fun i ↦ (v i).val x)
    let φFun (m : Combinatorics.Line T ι) (b : B) : D :=
      if h : InImg b then
        Sum.inl (π b, fun i ↦ match m.idxFun i with | none => b | some s => s.val (π b))
      else Sum.inr (m, ⟨b, h⟩)
    ((∃ (l' : Combinatorics.Line T ι) (y' : Fin n → B),
        RelMap R y' ∧ eFun w ∘ a = φFun l' ∘ y') ∨
      (∃ (w' : ι → T) (a' : Fin n → A), RelMap R a' ∧ eFun w ∘ a = eFun w' ∘ a')) ↔
    RelMap R a := by
  intro T D eFun φFun
  refine ⟨?_, fun ha ↦ Or.inr ⟨w, a, ha, rfl⟩⟩
  rintro (⟨l', y', hy', hEq⟩ | ⟨w', a', ha', hEq⟩)
  · obtain ⟨i₀, hi₀⟩ := l'.proper
    have hy'_eq : y' = (w i₀).val ∘ a := funext fun k ↦ by
      have hkEq := congrFun hEq k
      by_cases hk : InImg (y' k)
      · simp only [Function.comp_apply, φFun, eFun, hk, dite_true] at hkEq
        simpa [hi₀] using (congrFun (Prod.mk.inj (Sum.inl.inj hkEq)).2 i₀).symm
      · simp [φFun, eFun, hk] at hkEq
    rw [hy'_eq, (w i₀).val.map_rel] at hy'
    exact hy'
  · have ha_eq : a = a' := funext fun k ↦ by
      have hkEq := congrFun hEq k
      simp only [Function.comp_apply, eFun] at hkEq
      exact (Prod.mk.inj (Sum.inl.inj hkEq)).1
    exact ha_eq ▸ ha'

/-- The **Partite Lemma** for finite relational structures: given finite relational `L`-structures
`A` and `B`, a map `π : B → A` preserving a binary relation `lt : L.Relations 2`, and a color
count `r : ℕ`, there exist a finite relational `L`-structure `D`, an `lt`-preserving projection
`πD : D → A`, and a nonempty finite family `φ : Λ → (B ↪[L] D)` of `L`-embeddings with
`πD (φ l b) = π b` such that every `r`-coloring of `A ↪[L] D` is constant on all transversal
embeddings of `A` into some copy `φ l` of `B`. -/
theorem exists_relational_partite_lemma {L : Language.{u, v}} [L.IsRelational]
    (lt : L.Relations 2) (A B : Type) [Finite A] [Finite B]
    [L.Structure A] [L.Structure B] (π : B → A)
    (hπ : ∀ b₁ b₂ : B, RelMap lt ![b₁, b₂] → RelMap lt ![π b₁, π b₂]) (r : ℕ) :
    ∃ (D : Type) (_ : Fintype D) (_ : L.Structure D) (πD : D → A)
      (Λ : Type) (_ : Fintype Λ) (_ : Nonempty Λ) (φ : Λ → (B ↪[L] D)),
      (∀ u v : D, RelMap lt ![u, v] → RelMap lt ![πD u, πD v]) ∧
      (∀ l b, πD (φ l b) = π b) ∧
      ∀ χ : (A ↪[L] D) → Fin r, ∃ l : Λ,
        ∀ f₁ f₂ : A ↪[L] B, (∀ a, π (f₁ a) = a) → (∀ a, π (f₂ a) = a) →
          χ ((φ l).comp f₁) = χ ((φ l).comp f₂) := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have : Fintype B := Fintype.ofFinite B
  let T : Type := {t : A ↪[L] B // ∀ a, π (t a) = a}
  by_cases hT : Nonempty T
  · have hTfin : Finite T :=
      Finite.of_injective (fun t : T ↦ (t.val : A → B))
        (fun _ _ h ↦ Subtype.ext (DFunLike.coe_injective h))
    obtain ⟨ι, hιfin, hι⟩ :=
      Combinatorics.Line.exists_mono_in_high_dimension T (Option (Fin r))
    have hLne : Nonempty (Combinatorics.Line T ι) := by
      obtain ⟨l, -⟩ := hι (fun _ ↦ none)
      exact ⟨l⟩
    have hLfin : Finite (Combinatorics.Line T ι) := by
      have : Fintype T := Fintype.ofFinite T
      exact Finite.of_injective (fun l : Combinatorics.Line T ι ↦ l.idxFun)
        (fun _ _ h ↦ Combinatorics.Line.ext h)
    have hLfintype : Fintype (Combinatorics.Line T ι) := Fintype.ofFinite _
    let InImg (b : B) : Prop := ∃ t : T, t.val (π b) = b
    let D : Type := (A × (ι → B)) ⊕ (Combinatorics.Line T ι × {b : B // ¬ InImg b})
    let πD : D → A := Sum.elim Prod.fst (fun p ↦ π p.2.val)
    let eFun (w : ι → T) (a : A) : D := Sum.inl (a, fun i ↦ (w i).val a)
    let φFun (l : Combinatorics.Line T ι) (b : B) : D :=
      if h : InImg b then
        Sum.inl (π b, fun i ↦ match l.idxFun i with | none => b | some s => s.val (π b))
      else Sum.inr (l, ⟨b, h⟩)
    have hπD_φ : ∀ l b, πD (φFun l b) = π b := fun l b ↦ by
      by_cases hb : InImg b <;> simp [φFun, πD, hb]
    have hφ_comp_t : ∀ (l : Combinatorics.Line T ι) (t : T) (a : A),
        φFun l (t.val a) = eFun (l t) a := by
      intro l t a
      have hin : InImg (t.val a) := ⟨t, by rw [t.property a]⟩
      simp only [φFun, eFun, hin, dite_true, t.property a]
      refine congrArg Sum.inl (Prod.ext rfl (funext fun i ↦ ?_))
      cases hi : l.idxFun i <;> simp [Combinatorics.Line.coe_apply, hi]
    have hφ_inj : ∀ l : Combinatorics.Line T ι, Function.Injective (φFun l) := by
      intro l b₁ b₂ h
      by_cases h₁ : InImg b₁ <;> by_cases h₂ : InImg b₂
      · simp only [φFun, h₁, h₂, dite_true] at h
        obtain ⟨i₀, hi₀⟩ := l.proper
        simpa [hi₀] using congrFun (Prod.mk.inj (Sum.inl.inj h)).2 i₀
      · simp [φFun, h₁, h₂] at h
      · simp [φFun, h₁, h₂] at h
      · simp only [φFun, h₁, h₂, dite_false] at h
        exact congrArg Subtype.val (Prod.mk.inj (Sum.inr.inj h)).2
    let instD : L.Structure D :=
      { funMap := fun {n} ↦ isEmptyElim
        RelMap := fun {n} R x ↦
          (∃ (l : Combinatorics.Line T ι) (y : Fin n → B), RelMap R y ∧ x = φFun l ∘ y) ∨
          (∃ (w : ι → T) (a : Fin n → A), RelMap R a ∧ x = eFun w ∘ a) }
    let φEmb (l : Combinatorics.Line T ι) : @Embedding L B D _ instD :=
      { toFun := φFun l
        inj' := hφ_inj l
        map_fun' := fun {n} f ↦ isEmptyElim f
        map_rel' := fun {n} R y ↦ partite_phi_rel_iff π l R y }
    let eEmb (w : ι → T) : @Embedding L A D _ instD :=
      { toFun := eFun w
        inj' := fun a₁ a₂ h ↦ by simpa [πD, eFun] using congrArg πD h
        map_fun' := fun {n} f ↦ isEmptyElim f
        map_rel' := fun {n} R a ↦ partite_e_rel_iff π w R a }
    refine ⟨D, inferInstance, instD, πD, Combinatorics.Line T ι, hLfintype, hLne, φEmb,
      ?_, hπD_φ, ?_⟩
    · intro u v huv
      rcases huv with ⟨l, y, hy, hEq⟩ | ⟨w, a, ha, hEq⟩
      · have hu : πD u = π (y 0) := by simpa [hπD_φ] using congrArg πD (congrFun hEq 0)
        have hv : πD v = π (y 1) := by simpa [hπD_φ] using congrArg πD (congrFun hEq 1)
        rw [hu, hv]
        exact hπ (y 0) (y 1) (fun_fin2_eq y ▸ hy)
      · have hu : πD u = a 0 := by simpa [πD, eFun] using congrArg πD (congrFun hEq 0)
        have hv : πD v = a 1 := by simpa [πD, eFun] using congrArg πD (congrFun hEq 1)
        rw [hu, hv]
        exact fun_fin2_eq a ▸ ha
    · intro χ
      obtain ⟨l, c, hl⟩ := hι (fun w ↦ some (χ (eEmb w)))
      refine ⟨l, fun f₁ f₂ hf₁ hf₂ ↦ ?_⟩
      let t₁ : T := ⟨f₁, hf₁⟩
      let t₂ : T := ⟨f₂, hf₂⟩
      have h1 : (φEmb l).comp f₁ = eEmb (l t₁) := Embedding.ext fun a ↦ hφ_comp_t l t₁ a
      have h2 : (φEmb l).comp f₂ = eEmb (l t₂) := Embedding.ext fun a ↦ hφ_comp_t l t₂ a
      rw [h1, h2]
      exact Option.some_injective _ ((hl t₁).trans (hl t₂).symm)
  · refine ⟨B, inferInstance, inferInstance, π, Unit, inferInstance, ⟨()⟩,
      fun _ ↦ Embedding.refl L B, hπ, fun _ _ ↦ rfl, fun _ ↦ ⟨(), fun f₁ _ hf₁ _ ↦ ?_⟩⟩
    exact (hT ⟨⟨f₁, hf₁⟩⟩).elim

end PartiteLemma

/-! ### 3. The Partite Construction and Linear Extension -/

section PartiteConstruction

private lemma strictMono_fin_id_le {k : ℕ} {g : Fin k → Fin k} (hg : StrictMono g) :
    ∀ i : Fin k, i ≤ g i := by
  intro ⟨n, hn⟩
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hprev := ih (Nat.lt_of_succ_lt hn)
    have hlt : g ⟨n, Nat.lt_of_succ_lt hn⟩ < g ⟨n + 1, hn⟩ :=
      hg (show (⟨n, Nat.lt_of_succ_lt hn⟩ : Fin k) < ⟨n + 1, hn⟩ from Nat.lt_succ_self n)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt hprev hlt)

private lemma strictMono_fin_eq_id {k : ℕ} {g : Fin k → Fin k} (hg : StrictMono g) :
    g = id := by
  have hbij : Function.Bijective g := Finite.injective_iff_bijective.mp hg.injective
  let e : Fin k ≃ Fin k := Equiv.ofBijective g hbij
  have hsymm : StrictMono e.symm := by
    intro a b hab
    by_contra hnot
    push Not at hnot
    have hge : e (e.symm b) ≤ e (e.symm a) := hg.monotone hnot
    rw [e.apply_symm_apply, e.apply_symm_apply] at hge
    exact not_lt_of_ge hge hab
  funext i
  refine le_antisymm ?_ (strictMono_fin_id_le hg i)
  have h1 := strictMono_fin_id_le hsymm (e i)
  rw [e.symm_apply_apply] at h1
  exact h1

private lemma image_card_and_eq_orderIso {L : Language.{u, v}} {lt : L.Relations 2}
    {A P : Type} [Fintype A] [L.Structure A] [L.Structure P]
    (hA : IsLinearlyOrderedRel lt A) {N : ℕ} (π : P → Fin N)
    (hπ : ∀ u v : P, RelMap lt ![u, v] → π u < π v)
    (f : A ↪[L] P) :
    let _ : LinearOrder A :=
      @linearOrderOfSTO A (fun x y ↦ RelMap lt ![x, y]) hA (Classical.decRel _)
    (Finset.univ.image (π ∘ f)).card = Fintype.card A ∧
    ∀ (S : Finset (Fin N)) (hS : S.card = Fintype.card A),
      Finset.univ.image (π ∘ f) = S →
      ∀ a : A, π (f a) =
        (S.orderIsoOfFin hS ((Fintype.orderIsoFinOfCardEq A rfl).symm a)).val := by
  classical
  let _ : LinearOrder A :=
    @linearOrderOfSTO A (fun x y ↦ RelMap lt ![x, y]) hA (Classical.decRel _)
  have hstrict : StrictMono (π ∘ f) := fun a₁ a₂ hlt ↦
    hπ (f a₁) (f a₂) ((map_rel_pair f lt a₁ a₂).mpr hlt)
  refine ⟨?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hstrict.injective, Finset.card_univ]
  · intro S hS himg a
    let eA : Fin (Fintype.card A) ≃o A := Fintype.orderIsoFinOfCardEq A rfl
    let eS : Fin (Fintype.card A) ≃o S := S.orderIsoOfFin hS
    let g : Fin (Fintype.card A) → Fin (Fintype.card A) :=
      fun i ↦ eS.symm ⟨π (f (eA i)), by
        rw [← himg]
        exact Finset.mem_image.mpr ⟨eA i, Finset.mem_univ _, rfl⟩⟩
    have hg : StrictMono g := by
      intro i j hij
      rw [← eS.lt_iff_lt]
      simp only [g, OrderIso.apply_symm_apply]
      exact hstrict (eA.strictMono hij)
    have hval := congrFun (strictMono_fin_eq_id hg) (eA.symm a)
    have hsub :
        (⟨π (f (eA (eA.symm a))), by
          rw [← himg]
          exact Finset.mem_image.mpr ⟨eA (eA.symm a), Finset.mem_univ _, rfl⟩⟩ : S) =
        eS (eA.symm a) := by
      simpa [g] using congrArg eS hval
    simpa [eA, eS] using congrArg Subtype.val hsub

private lemma glue_rel_iff {L : Language.{u, v}}
    {P D Λ : Type} [L.Structure P] [L.Structure D] {N : ℕ}
    (π : P → Fin N) (S : Finset (Fin N))
    (instBS : L.Structure {x : P // π x ∈ S})
    (hBS : ∀ {n} (R : L.Relations n) (y : Fin n → {x : P // π x ∈ S}),
      instBS.RelMap R y ↔ RelMap R (Subtype.val ∘ y))
    (φ : Λ → @Embedding L {x : P // π x ∈ S} D instBS _) :
    let P' := D ⊕ (Λ × {x : P // π x ∉ S})
    let γFun (l : Λ) (x : P) : P' :=
      if h : π x ∈ S then Sum.inl (φ l ⟨x, h⟩) else Sum.inr (l, ⟨x, h⟩)
    let relP' : ∀ {n : ℕ}, L.Relations n → (Fin n → P') → Prop := fun {_} R u ↦
      (∃ d, RelMap R d ∧ u = Sum.inl ∘ d) ∨ (∃ l y, RelMap R y ∧ u = γFun l ∘ y)
    (∀ l, Function.Injective (γFun l)) ∧
    (∀ {n} (R : L.Relations n) (d : Fin n → D), relP' R (Sum.inl ∘ d) ↔ RelMap R d) ∧
    (∀ (l : Λ) {n} (R : L.Relations n) (y : Fin n → P), relP' R (γFun l ∘ y) ↔ RelMap R y) := by
  intro P' γFun relP'
  have hγ_inj : ∀ l : Λ, Function.Injective (γFun l) := by
    intro l x₁ x₂ h
    by_cases h₁ : π x₁ ∈ S <;> by_cases h₂ : π x₂ ∈ S
    · simp only [γFun, h₁, h₂, dite_true] at h
      exact congrArg Subtype.val ((φ l).injective (Sum.inl.inj h))
    · simp [γFun, h₁, h₂] at h
    · simp [γFun, h₁, h₂] at h
    · simp only [γFun, h₁, h₂, dite_false] at h
      exact congrArg Subtype.val (Prod.mk.inj (Sum.inr.inj h)).2
  refine ⟨hγ_inj, ?_, ?_⟩
  · intro n R d
    refine ⟨?_, fun hd ↦ Or.inl ⟨d, hd, rfl⟩⟩
    rintro (⟨d', hd', hEq⟩ | ⟨l, y, hy, hEq⟩)
    · have hdEq : d = d' := funext fun i ↦ Sum.inl.inj (congrFun hEq i)
      exact hdEq ▸ hd'
    · have hyS : ∀ i : Fin n, π (y i) ∈ S := fun i ↦ by
        by_contra hnot
        have hi := congrFun hEq i
        simp [γFun, hnot] at hi
      let yB : Fin n → {x : P // π x ∈ S} := fun i ↦ ⟨y i, hyS i⟩
      have hd_eq : d = φ l ∘ yB := funext fun i ↦ by
        have hi := congrFun hEq i
        simp only [Function.comp_apply, γFun, hyS i, dite_true] at hi
        exact Sum.inl.inj hi
      rw [hd_eq, (φ l).map_rel, hBS]
      exact hy
  · intro l n R y
    refine ⟨?_, fun hy ↦ Or.inr ⟨l, y, hy, rfl⟩⟩
    rintro (⟨d, hd, hEq⟩ | ⟨l', y', hy', hEq⟩)
    · have hyS : ∀ i : Fin n, π (y i) ∈ S := fun i ↦ by
        by_contra hnot
        have hi := congrFun hEq i
        simp [γFun, hnot] at hi
      let yB : Fin n → {x : P // π x ∈ S} := fun i ↦ ⟨y i, hyS i⟩
      have hd_eq : d = φ l ∘ yB := funext fun i ↦ by
        have hi := congrFun hEq i
        simp only [Function.comp_apply, γFun, hyS i, dite_true] at hi
        exact (Sum.inl.inj hi).symm
      rw [hd_eq, (φ l).map_rel, hBS] at hd
      exact hd
    · by_cases hnot : ∃ i : Fin n, π (y i) ∉ S
      · obtain ⟨i, hi⟩ := hnot
        have hiEq := congrFun hEq i
        simp only [Function.comp_apply, γFun, hi, dite_false] at hiEq
        by_cases hi' : π (y' i) ∈ S
        · simp [hi'] at hiEq
        · simp only [hi', dite_false] at hiEq
          obtain rfl : l = l' := (Prod.mk.inj (Sum.inr.inj hiEq)).1
          have hyEq : y = y' := funext fun j ↦ hγ_inj l (congrFun hEq j)
          exact hyEq ▸ hy'
      · push Not at hnot
        have hnot' : ∀ i : Fin n, π (y' i) ∈ S := fun i ↦ by
          by_contra hi'
          have hiEq := congrFun hEq i
          simp [γFun, hnot i, hi'] at hiEq
        let yB : Fin n → {x : P // π x ∈ S} := fun i ↦ ⟨y i, hnot i⟩
        let yB' : Fin n → {x : P // π x ∈ S} := fun i ↦ ⟨y' i, hnot' i⟩
        have hφEq : φ l ∘ yB = φ l' ∘ yB' := funext fun i ↦ by
          have hiEq := congrFun hEq i
          simp only [Function.comp_apply, γFun, hnot i, hnot' i, dite_true] at hiEq
          exact Sum.inl.inj hiEq
        have hrelB : instBS.RelMap R yB ↔ instBS.RelMap R yB' := by
          rw [← (φ l).map_rel, hφEq, (φ l').map_rel]
        exact (hBS R yB).mp (hrelB.mpr ((hBS R yB').mpr hy'))

private lemma exists_partite_step {L : Language.{u, v}} [L.IsRelational]
    (lt : L.Relations 2) (A P : Type) [Fintype A] [Finite P]
    [L.Structure A] [L.Structure P] (hA : IsLinearlyOrderedRel lt A)
    {N : ℕ} (π : P → Fin N) (hπ : ∀ u v : P, RelMap lt ![u, v] → π u < π v)
    (S : Finset (Fin N)) (hS : S.card = Fintype.card A) (r : ℕ) :
    ∃ (P' : Type) (_ : Fintype P') (_ : L.Structure P') (π' : P' → Fin N),
      (∀ u v : P', RelMap lt ![u, v] → π' u < π' v) ∧
      ∀ χ : (A ↪[L] P') → Fin r, ∃ γ : P ↪[L] P',
        (∀ x : P, π' (γ x) = π x) ∧
        ∀ f₁ f₂ : A ↪[L] P,
          Finset.univ.image (π ∘ f₁) = S → Finset.univ.image (π ∘ f₂) = S →
          χ (γ.comp f₁) = χ (γ.comp f₂) := by
  classical
  have : Fintype P := Fintype.ofFinite P
  let _ : LinearOrder A :=
    @linearOrderOfSTO A (fun x y ↦ RelMap lt ![x, y]) hA (Classical.decRel _)
  let eA : Fin (Fintype.card A) ≃o A := Fintype.orderIsoFinOfCardEq A rfl
  let αS : A ≃o S := eA.symm.trans (S.orderIsoOfFin hS)
  let BS : Type := {x : P // π x ∈ S}
  let instBS : L.Structure BS :=
    { funMap := fun {n} ↦ isEmptyElim
      RelMap := fun {n} R y ↦ RelMap R (Subtype.val ∘ y) }
  let πB : BS → A := fun x ↦ αS.symm ⟨π x.val, x.property⟩
  have hπB : ∀ b₁ b₂ : BS, instBS.RelMap lt ![b₁, b₂] → RelMap lt ![πB b₁, πB b₂] := by
    intro b₁ b₂ hrel
    have hcomp : Subtype.val ∘ ![b₁, b₂] = ![b₁.val, b₂.val] := by funext i; fin_cases i <;> rfl
    exact αS.symm.strictMono (hπ b₁.val b₂.val (hcomp ▸ hrel))
  obtain ⟨D, hDfin, instD, πD, Λ, hΛfin, _hΛne, φ, hπD, hφπ, hmono⟩ :=
    exists_relational_partite_lemma lt A BS πB hπB r
  let P' : Type := D ⊕ (Λ × {x : P // π x ∉ S})
  let π' : P' → Fin N := Sum.elim (fun d ↦ (αS (πD d)).val) (fun p ↦ π p.2.val)
  let γFun (l : Λ) (x : P) : P' :=
    if h : π x ∈ S then Sum.inl (φ l ⟨x, h⟩) else Sum.inr (l, ⟨x, h⟩)
  have hπ'_γ : ∀ l x, π' (γFun l x) = π x := fun l x ↦ by
    by_cases hx : π x ∈ S
    · simp only [γFun, π', hx, dite_true, Sum.elim_inl, hφπ, πB, OrderIso.apply_symm_apply]
    · simp [γFun, π', hx]
  obtain ⟨hγ_inj, hinl_rel, hγ_rel⟩ := glue_rel_iff π S instBS (fun _ _ ↦ Iff.rfl) φ
  let instP' : L.Structure P' :=
    { funMap := fun {n} ↦ isEmptyElim
      RelMap := fun {n} R u ↦
        (∃ d : Fin n → D, instD.RelMap R d ∧ u = Sum.inl ∘ d) ∨
        (∃ (l : Λ) (y : Fin n → P), RelMap R y ∧ u = γFun l ∘ y) }
  let ιD : @Embedding L D P' instD instP' :=
    { toFun := Sum.inl, inj' := Sum.inl_injective
      map_fun' := fun {n} f ↦ isEmptyElim f, map_rel' := fun {n} R d ↦ hinl_rel R d }
  let γEmb (l : Λ) : @Embedding L P P' _ instP' :=
    { toFun := γFun l, inj' := hγ_inj l
      map_fun' := fun {n} f ↦ isEmptyElim f, map_rel' := fun {n} R y ↦ hγ_rel l R y }
  refine ⟨P', inferInstance, instP', π', ?_, ?_⟩
  · intro u v huv
    rcases huv with ⟨d, hd, hEq⟩ | ⟨l, y, hy, hEq⟩
    · have hu : π' u = (αS (πD (d 0))).val := by simpa [π'] using congrArg π' (congrFun hEq 0)
      have hv : π' v = (αS (πD (d 1))).val := by simpa [π'] using congrArg π' (congrFun hEq 1)
      rw [hu, hv]
      exact αS.strictMono (hπD (d 0) (d 1) (fun_fin2_eq d ▸ hd))
    · have hu : π' u = π (y 0) := by simpa [hπ'_γ] using congrArg π' (congrFun hEq 0)
      have hv : π' v = π (y 1) := by simpa [hπ'_γ] using congrArg π' (congrFun hEq 1)
      rw [hu, hv]
      exact hπ (y 0) (y 1) (fun_fin2_eq y ▸ hy)
  · intro χ
    obtain ⟨l, hl⟩ := hmono (fun f ↦ χ (ιD.comp f))
    refine ⟨γEmb l, hπ'_γ l, fun f₁ f₂ hf₁ hf₂ ↦ ?_⟩
    have hf₁_eq := (image_card_and_eq_orderIso hA π hπ f₁).2 S hS hf₁
    have hf₂_eq := (image_card_and_eq_orderIso hA π hπ f₂).2 S hS hf₂
    have hf₁_mem : ∀ a : A, π (f₁ a) ∈ S := fun a ↦ by rw [hf₁_eq a]; exact (αS a).property
    have hf₂_mem : ∀ a : A, π (f₂ a) ∈ S := fun a ↦ by rw [hf₂_eq a]; exact (αS a).property
    let t₁ : @Embedding L A BS _ instBS :=
      { toFun := fun a ↦ ⟨f₁ a, hf₁_mem a⟩
        inj' := fun _ _ h ↦ f₁.injective (congrArg Subtype.val h)
        map_fun' := fun {n} f ↦ isEmptyElim f, map_rel' := fun {n} R a ↦ f₁.map_rel R a }
    let t₂ : @Embedding L A BS _ instBS :=
      { toFun := fun a ↦ ⟨f₂ a, hf₂_mem a⟩
        inj' := fun _ _ h ↦ f₂.injective (congrArg Subtype.val h)
        map_fun' := fun {n} f ↦ isEmptyElim f, map_rel' := fun {n} R a ↦ f₂.map_rel R a }
    have ht₁ : ∀ a, πB (t₁ a) = a := fun a ↦ by
      change αS.symm ⟨π (f₁ a), hf₁_mem a⟩ = a
      rw [show (⟨π (f₁ a), hf₁_mem a⟩ : S) = αS a from Subtype.ext (hf₁_eq a), αS.symm_apply_apply]
    have ht₂ : ∀ a, πB (t₂ a) = a := fun a ↦ by
      change αS.symm ⟨π (f₂ a), hf₂_mem a⟩ = a
      rw [show (⟨π (f₂ a), hf₂_mem a⟩ : S) = αS a from Subtype.ext (hf₂_eq a), αS.symm_apply_apply]
    have hcomp₁ : (γEmb l).comp f₁ = ιD.comp ((φ l).comp t₁) :=
      Embedding.ext fun a ↦ by
        change γFun l (f₁ a) = Sum.inl (φ l ⟨f₁ a, hf₁_mem a⟩)
        simp [γFun, hf₁_mem a]
    have hcomp₂ : (γEmb l).comp f₂ = ιD.comp ((φ l).comp t₂) :=
      Embedding.ext fun a ↦ by
        change γFun l (f₂ a) = Sum.inl (φ l ⟨f₂ a, hf₂_mem a⟩)
        simp [γFun, hf₂_mem a]
    rw [hcomp₁, hcomp₂]
    exact hl t₁ t₂ ht₁ ht₂

private lemma exists_partite_picture_list {L : Language.{u, v}} [L.IsRelational]
    (lt : L.Relations 2) (A P₀ : Type) [Fintype A] [Finite P₀]
    [L.Structure A] [L.Structure P₀] (hA : IsLinearlyOrderedRel lt A)
    {N : ℕ} (π₀ : P₀ → Fin N) (hπ₀ : ∀ u v : P₀, RelMap lt ![u, v] → π₀ u < π₀ v) (r : ℕ) :
    ∀ sets : List {S : Finset (Fin N) // S.card = Fintype.card A},
      ∃ (P : Type) (_ : Fintype P) (_ : L.Structure P) (π : P → Fin N),
        (∀ u v : P, RelMap lt ![u, v] → π u < π v) ∧
        ∀ χ : (A ↪[L] P) → Fin r, ∃ γ : P₀ ↪[L] P,
          (∀ x : P₀, π (γ x) = π₀ x) ∧
          ∀ S ∈ sets, ∀ f₁ f₂ : A ↪[L] P₀,
            Finset.univ.image (π₀ ∘ f₁) = S.val → Finset.univ.image (π₀ ∘ f₂) = S.val →
            χ (γ.comp f₁) = χ (γ.comp f₂)
  | [] =>
    ⟨P₀, Fintype.ofFinite P₀, inferInstance, π₀, hπ₀,
      fun _ ↦ ⟨Embedding.refl L P₀, fun _ ↦ rfl, fun _ h ↦ nomatch h⟩⟩
  | S :: rest => by
    obtain ⟨P, hPfin, instP, π, hπ, hrest⟩ :=
      exists_partite_picture_list lt A P₀ hA π₀ hπ₀ r rest
    obtain ⟨P', hP'fin, instP', π', hπ', hstep⟩ :=
      exists_partite_step lt A P hA π hπ S.val S.property r
    refine ⟨P', hP'fin, instP', π', hπ', fun χ ↦ ?_⟩
    obtain ⟨γ₁, hγ₁π, hγ₁mono⟩ := hstep χ
    obtain ⟨γ₀, hγ₀π, hγ₀mono⟩ := hrest (fun g ↦ χ (γ₁.comp g))
    refine ⟨γ₁.comp γ₀, fun x ↦ by simp [hγ₁π, hγ₀π], fun T hT f₁ f₂ hf₁ hf₂ ↦ ?_⟩
    rcases List.mem_cons.mp hT with hTS | hTrest
    · subst hTS
      have hπ_f₁ : Finset.univ.image (π ∘ (γ₀.comp f₁)) = T.val := by
        rw [show π ∘ (γ₀.comp f₁) = π₀ ∘ f₁ from funext fun a ↦ hγ₀π (f₁ a), hf₁]
      have hπ_f₂ : Finset.univ.image (π ∘ (γ₀.comp f₂)) = T.val := by
        rw [show π ∘ (γ₀.comp f₂) = π₀ ∘ f₂ from funext fun a ↦ hγ₀π (f₂ a), hf₂]
      simpa [Embedding.comp_assoc] using hγ₁mono (γ₀.comp f₁) (γ₀.comp f₂) hπ_f₁ hπ_f₂
    · simpa [Embedding.comp_assoc] using hγ₀mono T hTrest f₁ f₂ hf₁ hf₂

private lemma exists_linear_extension_of_lt_hom {L : Language.{u, v}} [L.IsRelational]
    (lt : L.Relations 2) (A B P : Type) [Finite P]
    [instA : L.Structure A] [instB : L.Structure B] [instP : L.Structure P]
    (hA : IsLinearlyOrderedRel lt A) (hB : IsLinearlyOrderedRel lt B)
    {N : ℕ} (π : P → Fin N) (hπ : ∀ u v : P, RelMap lt ![u, v] → π u < π v)
    {r : ℕ} (hP : RelPartitionArrow L A B P r) :
    ∃ (instC : L.Structure P),
      @IsLinearlyOrderedRel L lt P instC ∧
      @RelPartitionArrow L A B P instA instB instC r := by
  classical
  have : Fintype P := Fintype.ofFinite P
  let idx : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
  let ltExt (u v : P) : Prop := π u < π v ∨ (π u = π v ∧ idx u < idx v)
  have hlt_irrefl : ∀ u : P, ¬ ltExt u u := fun u hu ↦ by
    rcases hu with h | ⟨_, h⟩ <;> exact lt_irrefl _ h
  have hlt_trans : ∀ u v w : P, ltExt u v → ltExt v w → ltExt u w := by
    intro u v w huv hvw
    rcases huv with h1 | ⟨h1, h2⟩ <;> rcases hvw with h3 | ⟨h3, h4⟩
    · exact Or.inl (lt_trans h1 h3)
    · exact Or.inl (h3 ▸ h1)
    · exact Or.inl (h1.symm ▸ h3)
    · exact Or.inr ⟨h1.trans h3, lt_trans h2 h4⟩
  have hlt_tot : ∀ u v : P, u ≠ v → ltExt u v ∨ ltExt v u := by
    intro u v huv
    rcases lt_trichotomy (π u) (π v) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases lt_trichotomy (idx u) (idx v) with hlt' | heq' | hgt'
      · exact Or.inl (Or.inr ⟨heq, hlt'⟩)
      · exact (huv (idx.injective heq')).elim
      · exact Or.inr (Or.inr ⟨heq.symm, hgt'⟩)
    · exact Or.inr (Or.inl hgt)
  let instC : L.Structure P :=
    { funMap := fun {n} ↦ isEmptyElim
      RelMap := fun {n} R x ↦
        match n, R, x with
        | 2, R, x => if R = lt then ltExt (x 0) (x 1) else instP.RelMap R x
        | _, R, x => instP.RelMap R x }
  have hltC : ∀ u v : P, instC.RelMap lt ![u, v] ↔ ltExt u v := fun u v ↦ by
    change (if lt = lt then ltExt u v else instP.RelMap lt ![u, v]) ↔ ltExt u v
    simp
  have hC_lin : @IsLinearlyOrderedRel L lt P instC := by
    rw [isLinearlyOrderedRel_iff]
    refine ⟨fun x h ↦ hlt_irrefl x ((hltC x x).mp h),
      fun x y z hxy hyz ↦ (hltC x z).mpr (hlt_trans x y z ((hltC x y).mp hxy) ((hltC y z).mp hyz)),
      fun x y hxy ↦ ?_⟩
    rcases hlt_tot x y hxy with hlt | hgt
    · exact Or.inl ((hltC x y).mpr hlt)
    · exact Or.inr ((hltC y x).mpr hgt)
  let hlift : ∀ {M : Type} [instM : L.Structure M] (_ : IsLinearlyOrderedRel lt M),
      (@Embedding L M P instM instP) → @Embedding L M P instM instC := by
    intro M instM hM f
    refine
      { toFun := f, inj' := @Embedding.injective L M P instM instP f
        map_fun' := fun {n} fn ↦ isEmptyElim fn
        map_rel' := fun {n} R x ↦ ?_ }
    cases n with
    | zero => exact @Embedding.map_rel L M P instM instP f 0 R x
    | succ n₁ =>
      cases n₁ with
      | zero => exact @Embedding.map_rel L M P instM instP f 1 R x
      | succ n₂ =>
        cases n₂ with
        | zero =>
          by_cases hR : R = lt
          · rw [hR]
            have hx : x = ![x 0, x 1] := fun_fin2_eq x
            have hfx : f ∘ x = ![f (x 0), f (x 1)] := by funext i; fin_cases i <;> rfl
            rw [hfx, hltC]
            have hdir : ∀ a b : M, RelMap lt ![a, b] → ltExt (f a) (f b) := fun a b hab ↦
              Or.inl (hπ (f a) (f b) ((@map_rel_pair L M P instM instP _ _ _ f lt a b).mpr hab))
            refine ⟨fun hlt ↦ ?_, fun hrel ↦ hdir (x 0) (x 1) (hx ▸ hrel)⟩
            rw [hx]
            rcases hM.trichotomous (x 0) (x 1) with h01 | heq | h10
            · exact h01
            · rw [heq] at hlt; exact (hlt_irrefl (f (x 1)) hlt).elim
            · exact (hlt_irrefl (f (x 0)) (hlt_trans _ _ _ hlt (hdir (x 1) (x 0) h10))).elim
          · change (if R = lt then ltExt (f (x 0)) (f (x 1)) else instP.RelMap R (f ∘ x)) ↔
              instM.RelMap R x
            rw [ite_eq_right_iff.mpr fun h ↦ (hR h).elim]
            exact @Embedding.map_rel L M P instM instP f 2 R x
        | succ n₃ => exact @Embedding.map_rel L M P instM instP f (n₃ + 3) R x
  refine ⟨instC, hC_lin, ?_⟩
  rw [@relPartitionArrow_iff L A B P instA instB instC r]
  rw [@relPartitionArrow_iff L A B P instA instB instP r] at hP
  intro χ
  obtain ⟨g, hg⟩ := hP (fun f ↦ χ (hlift hA f))
  refine ⟨hlift hB g, fun f₁ f₂ ↦ ?_⟩
  have h1 : (hlift hB g).comp f₁ = hlift hA (@Embedding.comp L A B instA instB P instP g f₁) :=
    Embedding.ext fun _ ↦ rfl
  have h2 : (hlift hB g).comp f₂ = hlift hA (@Embedding.comp L A B instA instB P instP g f₂) :=
    Embedding.ext fun _ ↦ rfl
  rw [h1, h2]
  exact hg f₁ f₂

private lemma nesetrilRodl_relational_type0 {L : Language.{u, v}} [L.IsRelational]
    (lt : L.Relations 2) (A B : Type) [Finite A] [Finite B]
    [L.Structure A] [L.Structure B]
    (hA : IsLinearlyOrderedRel lt A) (hB : IsLinearlyOrderedRel lt B) (r : ℕ) :
    ∃ (C : Type) (_ : Fintype C) (_ : L.Structure C),
      IsLinearlyOrderedRel lt C ∧ RelPartitionArrow L A B C r := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have : Fintype B := Fintype.ofFinite B
  by_cases hr : r = 0
  · subst hr
    exact ⟨B, inferInstance, inferInstance, hB, relPartitionArrow_zero ⟨Embedding.refl L B⟩⟩
  have hrpos : 0 < r := Nat.pos_of_ne_zero hr
  let k : ℕ := Fintype.card A
  let m : ℕ := Fintype.card B
  obtain ⟨N, hN⟩ := Finset.exists_isHypergraphRamsey k (fun _ : Fin r ↦ m)
  let _ : LinearOrder B :=
    @linearOrderOfSTO B (fun x y ↦ RelMap lt ![x, y]) hB (Classical.decRel _)
  let eB : Fin m ≃o B := Fintype.orderIsoFinOfCardEq B rfl
  let P₀ : Type := {M : Finset (Fin N) // M.card = m} × B
  let instP₀ : L.Structure P₀ :=
    { funMap := fun {n} ↦ isEmptyElim
      RelMap := fun {n} R x ↦
        ∃ (M : {M : Finset (Fin N) // M.card = m}) (y : Fin n → B),
          RelMap R y ∧ x = fun i ↦ (M, y i) }
  let π₀ : P₀ → Fin N := fun p ↦ (p.1.val.orderIsoOfFin p.1.property (eB.symm p.2)).val
  have hπ₀ : ∀ u v : P₀, instP₀.RelMap lt ![u, v] → π₀ u < π₀ v := by
    intro u v huv
    obtain ⟨M, y, hy, hEq⟩ := huv
    have hu : u = (M, y 0) := congrFun hEq 0
    have hv : v = (M, y 1) := congrFun hEq 1
    rw [hu, hv]
    exact (M.val.orderIsoOfFin M.property).strictMono (eB.symm.strictMono (fun_fin2_eq y ▸ hy))
  let ιM (M : {M : Finset (Fin N) // M.card = m}) : @Embedding L B P₀ _ instP₀ :=
    { toFun := fun b ↦ (M, b), inj' := fun _ _ h ↦ (Prod.mk.inj h).2
      map_fun' := fun {n} f ↦ isEmptyElim f
      map_rel' := fun {n} R y ↦
        ⟨fun ⟨_, y', hy', hEq⟩ ↦ (funext fun i ↦ (Prod.mk.inj (congrFun hEq i)).2) ▸ hy',
          fun hy ↦ ⟨M, y, hy, rfl⟩⟩ }
  let allK : List {S : Finset (Fin N) // S.card = k} :=
    (Finset.univ : Finset {S : Finset (Fin N) // S.card = k}).toList
  obtain ⟨P, hPfin, instP, π, hπ, hP⟩ :=
    exists_partite_picture_list lt A P₀ hA π₀ hπ₀ r allK
  have hP_arrow : @RelPartitionArrow L A B P _ _ instP r := by
    rw [relPartitionArrow_iff]
    intro χ
    obtain ⟨γ, _, hγmono⟩ := hP χ
    let col : {S : Finset (Fin N) // S.card = k} → Fin r := fun S ↦
      if h : ∃ f : @Embedding L A P₀ _ instP₀, Finset.univ.image (π₀ ∘ f) = S.val then
        χ (γ.comp h.choose)
      else ⟨0, hrpos⟩
    obtain ⟨c, M, hMcard, hMmono⟩ := Finset.isHypergraphRamsey_iff.mp hN col
    refine ⟨γ.comp (ιM ⟨M, hMcard⟩), fun f₁ f₂ ↦ ?_⟩
    have hval : ∀ f : A ↪[L] B, χ ((γ.comp (ιM ⟨M, hMcard⟩)).comp f) = c := by
      intro f
      let g : @Embedding L A P₀ _ instP₀ := (ιM ⟨M, hMcard⟩).comp f
      let S : Finset (Fin N) := Finset.univ.image (π₀ ∘ g)
      have hScard : S.card = k := (image_card_and_eq_orderIso hA π₀ hπ₀ g).1
      have hSsub : S ⊆ M := fun x hx ↦ by
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
        exact (M.orderIsoOfFin hMcard (eB.symm (f a))).property
      have hex : ∃ h : @Embedding L A P₀ _ instP₀, Finset.univ.image (π₀ ∘ h) = S := ⟨g, rfl⟩
      have hcol_eq : col ⟨S, hScard⟩ = χ (γ.comp hex.choose) := by simp [col, hex]
      have hmono_eq : χ (γ.comp g) = χ (γ.comp hex.choose) :=
        hγmono ⟨S, hScard⟩ (Finset.mem_toList.mpr (Finset.mem_univ _)) g hex.choose rfl
          hex.choose_spec
      have hMc : col ⟨S, hScard⟩ = c := Finset.isUniformMono_iff.mp hMmono S hScard hSsub
      simpa [Embedding.comp_assoc, g] using hmono_eq.trans (hcol_eq.symm.trans hMc)
    rw [hval f₁, hval f₂]
  obtain ⟨instC, hClin, hCarrow⟩ :=
    exists_linear_extension_of_lt_hom lt A B P hA hB π hπ hP_arrow
  exact ⟨P, hPfin, instC, hClin, hCarrow⟩

end PartiteConstruction

/-! ### 4. The Unrestricted Relational Nešetřil–Rödl Theorem -/

section MainTheorem

/-- The **unrestricted relational Nešetřil–Rödl theorem**: for any relational first-order language
`L` (`[L.IsRelational]`) with a distinguished binary relation symbol `lt : L.Relations 2`, any
finite `lt`-linearly ordered `L`-structures `A` and `B`, and any number of colors `r : ℕ`, there
exists a finite `lt`-linearly ordered `L`-structure `C : Type` satisfying the structural partition
arrow `RelPartitionArrow L A B C r`. -/
theorem nesetrilRodl_relational {L : Language.{u, v}} [L.IsRelational]
    (lt : L.Relations 2) (A : Type w₁) (B : Type w₂) [Finite A] [Finite B]
    [L.Structure A] [L.Structure B]
    (hA : IsLinearlyOrderedRel lt A) (hB : IsLinearlyOrderedRel lt B) (r : ℕ) :
    ∃ (C : Type) (_ : Fintype C) (_ : L.Structure C),
      IsLinearlyOrderedRel lt C ∧ RelPartitionArrow L A B C r := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have : Fintype B := Fintype.ofFinite B
  let eA : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
  let eB : B ≃ Fin (Fintype.card B) := Fintype.equivFin B
  let instA' : L.Structure (Fin (Fintype.card A)) := eA.inducedStructure
  let instB' : L.Structure (Fin (Fintype.card B)) := eB.inducedStructure
  let isoA : @Equiv L A (Fin (Fintype.card A)) _ instA' := eA.inducedStructureEquiv
  let isoB : @Equiv L B (Fin (Fintype.card B)) _ instB' := eB.inducedStructureEquiv
  have hA' : @IsLinearlyOrderedRel L lt (Fin (Fintype.card A)) instA' :=
    (IsLinearlyOrderedRel.equiv_iff isoA).mp hA
  have hB' : @IsLinearlyOrderedRel L lt (Fin (Fintype.card B)) instB' :=
    (IsLinearlyOrderedRel.equiv_iff isoB).mp hB
  obtain ⟨C, hCfin, instC, hClin, hCarrow⟩ :=
    nesetrilRodl_relational_type0 lt (Fin (Fintype.card A)) (Fin (Fintype.card B)) hA' hB' r
  exact ⟨C, hCfin, instC, hClin,
    (relPartitionArrow_congr isoA isoB (Language.Equiv.refl L C)).mpr hCarrow⟩

/-- Universe-polymorphic form of the unrestricted relational Nešetřil–Rödl theorem, returning the
witness structure `C` in an arbitrary universe `Type w`. -/
theorem nesetrilRodl_relational_univ {L : Language.{u, v}} [L.IsRelational]
    (lt : L.Relations 2) (A : Type w₁) (B : Type w₂) [Finite A] [Finite B]
    [L.Structure A] [L.Structure B]
    (hA : IsLinearlyOrderedRel lt A) (hB : IsLinearlyOrderedRel lt B) (r : ℕ) :
    ∃ (C : Type w) (_ : Fintype C) (_ : L.Structure C),
      IsLinearlyOrderedRel lt C ∧ RelPartitionArrow L A B C r := by
  obtain ⟨C₀, hC₀fin, instC₀, hC₀lin, hC₀arrow⟩ :=
    nesetrilRodl_relational lt A B hA hB r
  let e : C₀ ≃ ULift.{w} C₀ := Equiv.ulift.symm
  let instC : L.Structure (ULift.{w} C₀) := e.inducedStructure
  let isoC : @Equiv L C₀ (ULift.{w} C₀) instC₀ instC := e.inducedStructureEquiv
  refine ⟨ULift.{w} C₀, inferInstance, instC,
    (IsLinearlyOrderedRel.equiv_iff isoC).mp hC₀lin, ?_⟩
  exact (relPartitionArrow_congr
    (Language.Equiv.refl L A) (Language.Equiv.refl L B) isoC).mp hC₀arrow

end MainTheorem

/-! ### 5. Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Non-vacuity and non-tautology separation for `IsLinearlyOrderedRel` on the nontrivial carrier
`Fin 2`: the strict order `<` satisfies `IsLinearlyOrderedRel`, whereas the empty binary relation
does not. -/
theorem exists_nontrivial_isLinearlyOrderedRel_separation :
    (∃ (L : Language.{0, 0}) (lt : L.Relations 2) (M : Type) (_ : Nontrivial M)
        (_ : L.Structure M), IsLinearlyOrderedRel lt M) ∧
    (∃ (L : Language.{0, 0}) (lt : L.Relations 2) (M : Type) (_ : Nontrivial M)
        (_ : L.Structure M), ¬ IsLinearlyOrderedRel lt M) := by
  let L : Language.{0, 0} := ⟨fun _ ↦ Empty, fun _ ↦ Unit⟩
  constructor
  · let instOrd : L.Structure (Fin 2) :=
      { funMap := fun {_} ↦ isEmptyElim
        RelMap := fun {k} _ x ↦ match k, x with | 2, x => x 0 < x 1 | _, _ => False }
    refine ⟨L, (), Fin 2, inferInstance, instOrd, ?_⟩
    rw [isLinearlyOrderedRel_iff]
    exact ⟨fun x h ↦ lt_irrefl x h, fun _ _ _ h1 h2 ↦ lt_trans h1 h2,
      fun _ _ hxy ↦ lt_or_gt_of_ne hxy⟩
  · let instEmpty : L.Structure (Fin 2) :=
      { funMap := fun {_} ↦ isEmptyElim, RelMap := fun _ _ ↦ False }
    refine ⟨L, (), Fin 2, inferInstance, instEmpty, fun h ↦ ?_⟩
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    rcases (isLinearlyOrderedRel_iff.mp h).2.2 0 1 h01 with hlt | hgt
    · exact hlt
    · exact hgt

/-- Non-vacuity and non-tautology separation for `RelPartitionArrow` on nontrivial linearly ordered
relational structures: Nešetřil–Rödl provides a positive Ramsey host `C` for `(Fin 2, Fin 3, 2)`,
while `Fin 3` itself fails `RelPartitionArrow` for `(Fin 2, Fin 3, 2)`. -/
theorem exists_nontrivial_relPartitionArrow_separation :
    (∃ (L : Language.{0, 0}) (_ : L.IsRelational) (lt : L.Relations 2)
        (A B C : Type) (_ : Nontrivial A) (_ : Nontrivial B) (_ : Nontrivial C)
        (_ : L.Structure A) (_ : L.Structure B) (_ : L.Structure C),
        IsLinearlyOrderedRel lt A ∧ IsLinearlyOrderedRel lt B ∧ IsLinearlyOrderedRel lt C ∧
        RelPartitionArrow L A B C 2) ∧
    (∃ (L : Language.{0, 0}) (_ : L.IsRelational) (lt : L.Relations 2)
        (A B C : Type) (_ : Nontrivial A) (_ : Nontrivial B) (_ : Nontrivial C)
        (_ : L.Structure A) (_ : L.Structure B) (_ : L.Structure C),
        IsLinearlyOrderedRel lt A ∧ IsLinearlyOrderedRel lt B ∧ IsLinearlyOrderedRel lt C ∧
        ¬ RelPartitionArrow L A B C 2) := by
  let L : Language.{0, 0} := ⟨fun _ ↦ Empty, fun _ ↦ Unit⟩
  have hRel : L.IsRelational := fun _ ↦ inferInstanceAs (IsEmpty Empty)
  let instOrd (n : ℕ) : L.Structure (Fin n) :=
    { funMap := fun {_} ↦ isEmptyElim
      RelMap := fun {k} _ x ↦ match k, x with | 2, x => x 0 < x 1 | _, _ => False }
  have hlin : ∀ n, @IsLinearlyOrderedRel L () (Fin n) (instOrd n) := fun n ↦ by
    rw [isLinearlyOrderedRel_iff]
    exact ⟨fun x h ↦ lt_irrefl x h, fun _ _ _ h1 h2 ↦ lt_trans h1 h2,
      fun _ _ hxy ↦ lt_or_gt_of_ne hxy⟩
  let inst2 := instOrd 2
  let inst3 := instOrd 3
  constructor
  · obtain ⟨C, _, instC, hClin, hCarrow⟩ :=
      nesetrilRodl_relational (L := L) () (Fin 2) (Fin 3) (hlin 2) (hlin 3) 2
    obtain ⟨g, -⟩ := relPartitionArrow_iff.mp hCarrow (fun _ ↦ 0)
    have hCnt : Nontrivial C :=
      ⟨⟨g 0, g 1, fun h ↦ absurd (g.injective h) (by decide)⟩⟩
    exact ⟨L, hRel, (), Fin 2, Fin 3, C,
      inferInstance, inferInstance, hCnt, inst2, inst3, instC, hlin 2, hlin 3, hClin, hCarrow⟩
  · refine ⟨L, hRel, (), Fin 2, Fin 3, Fin 3,
      inferInstance, inferInstance, inferInstance, inst2, inst3, inst3,
      hlin 2, hlin 3, hlin 3, ?_⟩
    intro harrow
    let χ : (@Embedding L (Fin 2) (Fin 3) inst2 inst3) → Fin 2 :=
      fun f ↦ if f 0 = 0 then 0 else 1
    obtain ⟨g, hg⟩ := relPartitionArrow_iff.mp harrow χ
    have hg_strict : StrictMono g := fun a b hab ↦ (map_rel_pair g () a b).mpr hab
    have hg_id : (g : Fin 3 → Fin 3) = id := strictMono_fin_eq_id hg_strict
    let mkEmb : ∀ (e : Fin 2 → Fin 3), StrictMono e → @Embedding L (Fin 2) (Fin 3) inst2 inst3 :=
      fun e he ↦
        { toFun := e, inj' := he.injective, map_fun' := fun {_} fn ↦ isEmptyElim fn
          map_rel' := fun {n} R x ↦ by
            cases n with
            | zero => exact Iff.rfl
            | succ n₁ =>
              cases n₁ with
              | zero => exact Iff.rfl
              | succ n₂ =>
                cases n₂ with
                | zero => exact he.lt_iff_lt
                | succ _ => exact Iff.rfl }
    let f₁ := mkEmb (fun i ↦ Fin.castLE (by decide) i) (fun _ _ h ↦ h)
    let f₂ := mkEmb Fin.succ (fun _ _ h ↦ Fin.succ_lt_succ_iff.mpr h)
    have hEq := hg f₁ f₂
    have h1 : g (f₁ 0) = 0 := by
      have hf1 : f₁ 0 = 0 := rfl
      rw [hf1, congrFun hg_id 0]; rfl
    have h2 : g (f₂ 0) = 1 := by
      have hf2 : f₂ 0 = 1 := rfl
      rw [hf2, congrFun hg_id 1]; rfl
    simp [χ, Embedding.comp_apply, h1, h2] at hEq

end Witnesses

end PaperLib.FirstOrder.Language
