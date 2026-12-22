module

public import Mathlib.Algebra.Group.Subgroup.Ker

import Mathlib.Algebra.Group.Int.Defs

/-!
# Commuting Squares and Universal Pushout Squares of Groups

This module develops commuting squares of multiplicative homomorphisms at `MulOneClass` generality
and universal pushout squares of groups directly on `MonoidHom` and `Group`: functoriality under
postcomposition and precomposition, equalizer-subgroup and subgroup-join uniqueness criteria,
universal cocone descent `Group.IsPushoutSquare.desc`, invariance under group isomorphisms,
canonical pushout apex isomorphisms `Group.IsPushoutSquare.mulEquiv`, subgroup-join generation of
pushout apices, and unique extension of commuting cocones into arbitrary monoids via unit groups
`Group.IsPushoutSquare.descMonoid`.

## Main declarations

- `MonoidHom.IsCommutingSquare`, `MonoidHom.isCommutingSquare_iff`,
  `MonoidHom.isCommutingSquare_iff_forall`, `MonoidHom.IsCommutingSquare.symm`,
  `MonoidHom.IsCommutingSquare.comp`, `MonoidHom.IsCommutingSquare.precomp`: commuting squares of
  `MonoidHom`s and functoriality operations
- `MonoidHom.range_le_eqLocus_iff`, `MonoidHom.sup_range_le_eqLocus`,
  `MonoidHom.eqLocus_eq_top_of_sup_range_eq_top`, `MonoidHom.ext_of_sup_range_eq_top`,
  `MonoidHom.eq_of_comp_eq_of_sup_range_eq_top`: equalizer-subgroup and join-generation uniqueness
  criteria for monoid homomorphisms out of a group
- `Group.IsPushoutSquare`, `Group.IsPushoutSquare.desc`, `Group.IsPushoutSquare.of_mulEquiv`,
  `Group.IsPushoutSquare.congr_iff`, `Group.IsPushoutSquare.mulEquiv`: universal pushout squares of
  groups, universal cocone descent, isomorphism invariance, and canonical apex isomorphisms
- `Group.IsPushoutSquare.sup_range_eq_top`, `Group.IsPushoutSquare.hom_ext`,
  `Group.IsPushoutSquare.existsUnique_monoidHom`, `Group.IsPushoutSquare.descMonoid`,
  `Group.IsPushoutSquare.eq_descMonoid_of_comp_eq`: subgroup-join generation and universal cocone
  descent into arbitrary monoids

## References

* Robert D. Gray, Alex Levine, *The Diophantine problem in the Baumslag-Gersten group*,
  arXiv:2607.24189 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MonoidHom

section CommutingSquare

variable {M₀ M₁ M₂ M : Type*}
  [MulOneClass M₀] [MulOneClass M₁] [MulOneClass M₂] [MulOneClass M]

/-- Four multiplicative homomorphisms $i_1 : M_0 \to^* M_1$, $i_2 : M_0 \to^* M_2$,
$j_1 : M_1 \to^* M$, and $j_2 : M_2 \to^* M$ between `MulOneClass` types form a commuting square if
$j_1 \circ i_1 = j_2 \circ i_2$. -/
def IsCommutingSquare (i₁ : M₀ →* M₁) (i₂ : M₀ →* M₂)
    (j₁ : M₁ →* M) (j₂ : M₂ →* M) : Prop :=
  j₁.comp i₁ = j₂.comp i₂

/-- Explicit equational unfolding of `MonoidHom.IsCommutingSquare`. -/
lemma isCommutingSquare_def (i₁ : M₀ →* M₁) (i₂ : M₀ →* M₂)
    (j₁ : M₁ →* M) (j₂ : M₂ →* M) :
    i₁.IsCommutingSquare i₂ j₁ j₂ = (j₁.comp i₁ = j₂.comp i₂) :=
  rfl

/-- Characterization of `MonoidHom.IsCommutingSquare` as the composition equality
$j_1 \circ i_1 = j_2 \circ i_2$. -/
@[simp, grind =]
lemma isCommutingSquare_iff (i₁ : M₀ →* M₁) (i₂ : M₀ →* M₂)
    (j₁ : M₁ →* M) (j₂ : M₂ →* M) :
    i₁.IsCommutingSquare i₂ j₁ j₂ ↔ j₁.comp i₁ = j₂.comp i₂ :=
  Iff.rfl

/-- Elementwise characterization of `MonoidHom.IsCommutingSquare`: the square
$(i_1, i_2, j_1, j_2)$ commutes if and only if $j_1(i_1(x)) = j_2(i_2(x))$ for every
$x \in M_0$. -/
theorem isCommutingSquare_iff_forall (i₁ : M₀ →* M₁) (i₂ : M₀ →* M₂)
    (j₁ : M₁ →* M) (j₂ : M₂ →* M) :
    i₁.IsCommutingSquare i₂ j₁ j₂ ↔ ∀ x : M₀, j₁ (i₁ x) = j₂ (i₂ x) := by
  simp only [isCommutingSquare_iff, MonoidHom.ext_iff, MonoidHom.comp_apply]

/-- Underlying homomorphism-composition equality $j_1 \circ i_1 = j_2 \circ i_2$ of a commuting
square. -/
theorem IsCommutingSquare.w {i₁ : M₀ →* M₁} {i₂ : M₀ →* M₂}
    {j₁ : M₁ →* M} {j₂ : M₂ →* M} (h : i₁.IsCommutingSquare i₂ j₁ j₂) :
    j₁.comp i₁ = j₂.comp i₂ :=
  h

/-- Every element $x \in M_0$ satisfies $j_1(i_1(x)) = j_2(i_2(x))$ in a commuting square
$(i_1, i_2, j_1, j_2)$. -/
theorem IsCommutingSquare.apply_eq {i₁ : M₀ →* M₁} {i₂ : M₀ →* M₂}
    {j₁ : M₁ →* M} {j₂ : M₂ →* M} (h : i₁.IsCommutingSquare i₂ j₁ j₂) (x : M₀) :
    j₁ (i₁ x) = j₂ (i₂ x) :=
  DFunLike.congr_fun h x

/-- Symmetry of `MonoidHom.IsCommutingSquare` under swapping the two branches $(i_1, j_1)$ and
$(i_2, j_2)$. -/
theorem IsCommutingSquare.symm {i₁ : M₀ →* M₁} {i₂ : M₀ →* M₂}
    {j₁ : M₁ →* M} {j₂ : M₂ →* M} (h : i₁.IsCommutingSquare i₂ j₁ j₂) :
    i₂.IsCommutingSquare i₁ j₂ j₁ :=
  Eq.symm h

/-- Postcomposing a commuting square $(i_1, i_2, j_1, j_2)$ with any multiplicative homomorphism
$\Phi : M \to^* N$ yields a commuting square $(i_1, i_2, \Phi \circ j_1, \Phi \circ j_2)$. -/
theorem IsCommutingSquare.comp {N : Type*} [MulOneClass N]
    {i₁ : M₀ →* M₁} {i₂ : M₀ →* M₂} {j₁ : M₁ →* M} {j₂ : M₂ →* M}
    (h : i₁.IsCommutingSquare i₂ j₁ j₂) (Φ : M →* N) :
    i₁.IsCommutingSquare i₂ (Φ.comp j₁) (Φ.comp j₂) := by
  rw [isCommutingSquare_iff, comp_assoc, h.w, ← comp_assoc]

/-- Precomposing a commuting square $(i_1, i_2, j_1, j_2)$ along its base with any multiplicative
homomorphism $\psi : N_0 \to^* M_0$ yields a commuting square
$(i_1 \circ \psi, i_2 \circ \psi, j_1, j_2)$. -/
theorem IsCommutingSquare.precomp {N₀ : Type*} [MulOneClass N₀]
    {i₁ : M₀ →* M₁} {i₂ : M₀ →* M₂} {j₁ : M₁ →* M} {j₂ : M₂ →* M}
    (h : i₁.IsCommutingSquare i₂ j₁ j₂) (ψ : N₀ →* M₀) :
    (i₁.comp ψ).IsCommutingSquare (i₂.comp ψ) j₁ j₂ := by
  rw [isCommutingSquare_iff, ← comp_assoc, h.w, comp_assoc]

end CommutingSquare

section CommutingSquareWitnesses

/-- On any `MulOneClass` type $M$, four copies of the identity homomorphism form a commuting
square. -/
theorem isCommutingSquare_id (M : Type*) [MulOneClass M] :
    (MonoidHom.id M).IsCommutingSquare (MonoidHom.id M) (MonoidHom.id M) (MonoidHom.id M) :=
  rfl

/-- On any nontrivial `MulOneClass` type $M$, the identity homomorphism and the trivial
homomorphism $1$ do not form a commuting square over the identity span. -/
theorem not_isCommutingSquare_id_one {M : Type*} [MulOneClass M] [Nontrivial M] :
    ¬ (MonoidHom.id M).IsCommutingSquare (MonoidHom.id M) (MonoidHom.id M) 1 := by
  obtain ⟨x, hx⟩ := exists_ne (1 : M)
  rw [isCommutingSquare_iff_forall]
  exact fun h ↦ hx (h x)

/-- Non-vacuity witness: there exists a nontrivial group carrying a commuting square of
endomorphisms. -/
theorem exists_nontrivial_isCommutingSquare :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (i₁ i₂ j₁ j₂ : G →* G),
      i₁.IsCommutingSquare i₂ j₁ j₂ := by
  have hZ : Nontrivial (Multiplicative ℤ) :=
    ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩
  exact ⟨Multiplicative ℤ, inferInstance, hZ,
    MonoidHom.id _, MonoidHom.id _, MonoidHom.id _, MonoidHom.id _,
    isCommutingSquare_id (Multiplicative ℤ)⟩

/-- Non-tautology witness: there exists a nontrivial group carrying four endomorphisms that fail to
form a commuting square. -/
theorem exists_nontrivial_not_isCommutingSquare :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (i₁ i₂ j₁ j₂ : G →* G),
      ¬ i₁.IsCommutingSquare i₂ j₁ j₂ := by
  have hZ : Nontrivial (Multiplicative ℤ) :=
    ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩
  exact ⟨Multiplicative ℤ, inferInstance, hZ,
    MonoidHom.id _, MonoidHom.id _, MonoidHom.id _, 1,
    not_isCommutingSquare_id_one⟩

end CommutingSquareWitnesses

section RangeEqLocus

variable {G₁ G M : Type*} [Group G₁] [Group G] [Monoid M]

/-- For a group homomorphism $j : G_1 \to^* G$ and two monoid homomorphisms $\Phi, \Psi : G \to^* M$
into a monoid $M$, the range subgroup $j.\mathrm{range}$ is contained in the equalizer subgroup
$\Phi.\mathrm{eqLocus}\ \Psi$ if and only if $\Phi \circ j = \Psi \circ j$. -/
@[simp, grind =]
theorem range_le_eqLocus_iff (j : G₁ →* G) (Φ Ψ : G →* M) :
    j.range ≤ Φ.eqLocus Ψ ↔ Φ.comp j = Ψ.comp j := by
  constructor
  · intro h
    ext x
    exact h ⟨x, rfl⟩
  · rintro h _ ⟨x, rfl⟩
    exact DFunLike.congr_fun h x

end RangeEqLocus

section SupRangeEqLocus

variable {G₁ G₂ G M : Type*} [Group G₁] [Group G₂] [Group G] [Monoid M]

/-- If monoid homomorphisms $\Phi, \Psi : G \to^* M$ into a monoid $M$ agree after precomposition
with $j_1 : G_1 \to^* G$ and $j_2 : G_2 \to^* G$, then the subgroup join
$j_1.\mathrm{range} \sqcup j_2.\mathrm{range}$ lies in the equalizer subgroup
$\Phi.\mathrm{eqLocus}\ \Psi$. -/
theorem sup_range_le_eqLocus {j₁ : G₁ →* G} {j₂ : G₂ →* G} {Φ Ψ : G →* M}
    (h₁ : Φ.comp j₁ = Ψ.comp j₁) (h₂ : Φ.comp j₂ = Ψ.comp j₂) :
    j₁.range ⊔ j₂.range ≤ Φ.eqLocus Ψ :=
  sup_le ((range_le_eqLocus_iff j₁ Φ Ψ).mpr h₁) ((range_le_eqLocus_iff j₂ Φ Ψ).mpr h₂)

/-- If the images of $j_1 : G_1 \to^* G$ and $j_2 : G_2 \to^* G$ generate $G$ as a subgroup
($j_1.\mathrm{range} \sqcup j_2.\mathrm{range} = \top$) and monoid homomorphisms
$\Phi, \Psi : G \to^* M$ agree along $j_1$ and $j_2$, then $\Phi.\mathrm{eqLocus}\ \Psi = \top$. -/
theorem eqLocus_eq_top_of_sup_range_eq_top {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (hgen : j₁.range ⊔ j₂.range = ⊤) {Φ Ψ : G →* M}
    (h₁ : Φ.comp j₁ = Ψ.comp j₁) (h₂ : Φ.comp j₂ = Ψ.comp j₂) :
    Φ.eqLocus Ψ = ⊤ :=
  top_unique (hgen ▸ sup_range_le_eqLocus h₁ h₂)

/-- Epimorphic uniqueness from subgroup-join generation: if
$j_1.\mathrm{range} \sqcup j_2.\mathrm{range} = \top$, then any two monoid homomorphisms
$\Phi, \Psi : G \to^* M$ into a monoid $M$ satisfying $\Phi \circ j_1 = \Psi \circ j_1$ and
$\Phi \circ j_2 = \Psi \circ j_2$ are equal. -/
theorem ext_of_sup_range_eq_top {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (hgen : j₁.range ⊔ j₂.range = ⊤) {Φ Ψ : G →* M}
    (h₁ : Φ.comp j₁ = Ψ.comp j₁) (h₂ : Φ.comp j₂ = Ψ.comp j₂) :
    Φ = Ψ :=
  eq_of_eqOn_top (eqLocus_eq_top_of_sup_range_eq_top hgen h₁ h₂).ge

/-- Uniqueness of monoid homomorphisms extending a pair $(f_1, f_2)$ along $(j_1, j_2)$ when
$j_1.\mathrm{range} \sqcup j_2.\mathrm{range} = \top$. -/
theorem eq_of_comp_eq_of_sup_range_eq_top {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (hgen : j₁.range ⊔ j₂.range = ⊤) {f₁ : G₁ →* M} {f₂ : G₂ →* M} {Φ Ψ : G →* M}
    (hΦ₁ : Φ.comp j₁ = f₁) (hΦ₂ : Φ.comp j₂ = f₂)
    (hΨ₁ : Ψ.comp j₁ = f₁) (hΨ₂ : Ψ.comp j₂ = f₂) :
    Φ = Ψ :=
  ext_of_sup_range_eq_top hgen (hΦ₁.trans hΨ₁.symm) (hΦ₂.trans hΨ₂.symm)

end SupRangeEqLocus

end MonoidHom

namespace Group

section PushoutSquare

universe w

variable {G₀ G₁ G₂ G : Type*} [Group G₀] [Group G₁] [Group G₂] [Group G]

/-- Four group homomorphisms $i_1 : G_0 \to^* G_1$, $i_2 : G_0 \to^* G_2$, $j_1 : G_1 \to^* G$, and
$j_2 : G_2 \to^* G$ form a universal pushout square of groups (for target groups in universe $w$)
if $(i_1, i_2, j_1, j_2)$ commutes and every commuting cocone $(f_1 : G_1 \to^* K,
f_2 : G_2 \to^* K)$ into a group $K$ in universe $w$ factors uniquely through $(j_1, j_2)$. -/
def IsPushoutSquare (i₁ : G₀ →* G₁) (i₂ : G₀ →* G₂)
    (j₁ : G₁ →* G) (j₂ : G₂ →* G) : Prop :=
  i₁.IsCommutingSquare i₂ j₁ j₂ ∧
    ∀ {K : Type w} [Group K] (f₁ : G₁ →* K) (f₂ : G₂ →* K),
      i₁.IsCommutingSquare i₂ f₁ f₂ → ∃! Φ : G →* K, Φ.comp j₁ = f₁ ∧ Φ.comp j₂ = f₂

/-- Explicit equational unfolding of `Group.IsPushoutSquare`. -/
lemma isPushoutSquare_def (i₁ : G₀ →* G₁) (i₂ : G₀ →* G₂)
    (j₁ : G₁ →* G) (j₂ : G₂ →* G) :
    IsPushoutSquare.{w} i₁ i₂ j₁ j₂ =
      (i₁.IsCommutingSquare i₂ j₁ j₂ ∧
        ∀ {K : Type w} [Group K] (f₁ : G₁ →* K) (f₂ : G₂ →* K),
          i₁.IsCommutingSquare i₂ f₁ f₂ → ∃! Φ : G →* K, Φ.comp j₁ = f₁ ∧ Φ.comp j₂ = f₂) :=
  rfl

/-- Characterization of `Group.IsPushoutSquare` as commutativity together with unique cocone
factorization into target groups in universe $w$. -/
@[simp, grind =]
lemma isPushoutSquare_iff (i₁ : G₀ →* G₁) (i₂ : G₀ →* G₂)
    (j₁ : G₁ →* G) (j₂ : G₂ →* G) :
    IsPushoutSquare.{w} i₁ i₂ j₁ j₂ ↔
      i₁.IsCommutingSquare i₂ j₁ j₂ ∧
        ∀ {K : Type w} [Group K] (f₁ : G₁ →* K) (f₂ : G₂ →* K),
          i₁.IsCommutingSquare i₂ f₁ f₂ → ∃! Φ : G →* K, Φ.comp j₁ = f₁ ∧ Φ.comp j₂ = f₂ :=
  Iff.rfl

/-- Every universal pushout square of groups is a commuting square. -/
lemma IsPushoutSquare.isCommutingSquare {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{w} i₁ i₂ j₁ j₂) :
    i₁.IsCommutingSquare i₂ j₁ j₂ :=
  h.1

/-- Underlying composition equality $j_1 \circ i_1 = j_2 \circ i_2$ of a universal pushout square
of groups. -/
lemma IsPushoutSquare.w {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{w} i₁ i₂ j₁ j₂) :
    j₁.comp i₁ = j₂.comp i₂ :=
  h.1

/-- Universal cocone factorization property of a group pushout square into any target group $K$ in
universe $w$. -/
lemma IsPushoutSquare.existsUnique {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{w} i₁ i₂ j₁ j₂)
    {K : Type w} [Group K] (f₁ : G₁ →* K) (f₂ : G₂ →* K)
    (hf : i₁.IsCommutingSquare i₂ f₁ f₂) :
    ∃! Φ : G →* K, Φ.comp j₁ = f₁ ∧ Φ.comp j₂ = f₂ :=
  h.2 f₁ f₂ hf

/-- Symmetry of `Group.IsPushoutSquare` under swapping the two branches $(i_1, j_1)$ and
$(i_2, j_2)$. -/
theorem IsPushoutSquare.symm {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{w} i₁ i₂ j₁ j₂) :
    IsPushoutSquare.{w} i₂ i₁ j₂ j₁ := by
  refine ⟨h.isCommutingSquare.symm, fun {K} _ f₂ f₁ hcomm ↦ ?_⟩
  obtain ⟨Φ, ⟨hΦ₁, hΦ₂⟩, huniq⟩ := h.existsUnique f₁ f₂ hcomm.symm
  exact ⟨Φ, ⟨hΦ₂, hΦ₁⟩, fun Ψ ⟨hΨ₂, hΨ₁⟩ ↦ huniq Ψ ⟨hΨ₁, hΨ₂⟩⟩

/-- Induced group homomorphism $G \to^* K$ descending a commuting cocone
$(f_1 : G_1 \to^* K, f_2 : G_2 \to^* K)$ along a universal pushout square of groups. -/
noncomputable def IsPushoutSquare.desc {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{w} i₁ i₂ j₁ j₂)
    {K : Type w} [Group K] (f₁ : G₁ →* K) (f₂ : G₂ →* K)
    (hf : i₁.IsCommutingSquare i₂ f₁ f₂) : G →* K :=
  (h.existsUnique f₁ f₂ hf).choose

/-- Explicit equational unfolding of `Group.IsPushoutSquare.desc`. -/
lemma IsPushoutSquare.desc_def {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{w} i₁ i₂ j₁ j₂)
    {K : Type w} [Group K] (f₁ : G₁ →* K) (f₂ : G₂ →* K)
    (hf : i₁.IsCommutingSquare i₂ f₁ f₂) :
    h.desc f₁ f₂ hf = (h.existsUnique f₁ f₂ hf).choose :=
  rfl

/-- Precomposing `h.desc f₁ f₂ hf` with the left leg `j₁` recovers `f₁`. -/
@[simp, grind =]
lemma IsPushoutSquare.desc_comp_left {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{w} i₁ i₂ j₁ j₂)
    {K : Type w} [Group K] (f₁ : G₁ →* K) (f₂ : G₂ →* K)
    (hf : i₁.IsCommutingSquare i₂ f₁ f₂) :
    (h.desc f₁ f₂ hf).comp j₁ = f₁ :=
  (h.existsUnique f₁ f₂ hf).choose_spec.1.1

/-- Precomposing `h.desc f₁ f₂ hf` with the right leg `j₂` recovers `f₂`. -/
@[simp, grind =]
lemma IsPushoutSquare.desc_comp_right {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{w} i₁ i₂ j₁ j₂)
    {K : Type w} [Group K] (f₁ : G₁ →* K) (f₂ : G₂ →* K)
    (hf : i₁.IsCommutingSquare i₂ f₁ f₂) :
    (h.desc f₁ f₂ hf).comp j₂ = f₂ :=
  (h.existsUnique f₁ f₂ hf).choose_spec.1.2

/-- Evaluating `h.desc f₁ f₂ hf` on an element `j₁ x` from the left factor yields `f₁ x`. -/
@[simp, grind =]
lemma IsPushoutSquare.desc_apply_left {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{w} i₁ i₂ j₁ j₂)
    {K : Type w} [Group K] (f₁ : G₁ →* K) (f₂ : G₂ →* K)
    (hf : i₁.IsCommutingSquare i₂ f₁ f₂) (x : G₁) :
    h.desc f₁ f₂ hf (j₁ x) = f₁ x :=
  DFunLike.congr_fun (h.desc_comp_left f₁ f₂ hf) x

/-- Evaluating `h.desc f₁ f₂ hf` on an element `j₂ y` from the right factor yields `f₂ y`. -/
@[simp, grind =]
lemma IsPushoutSquare.desc_apply_right {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{w} i₁ i₂ j₁ j₂)
    {K : Type w} [Group K] (f₁ : G₁ →* K) (f₂ : G₂ →* K)
    (hf : i₁.IsCommutingSquare i₂ f₁ f₂) (y : G₂) :
    h.desc f₁ f₂ hf (j₂ y) = f₂ y :=
  DFunLike.congr_fun (h.desc_comp_right f₁ f₂ hf) y

/-- Uniqueness characterization of `Group.IsPushoutSquare.desc`: any group homomorphism
$\Phi : G \to^* K$ restricting to $(f_1, f_2)$ along $(j_1, j_2)$ equals `h.desc f₁ f₂ hf`. -/
theorem IsPushoutSquare.eq_desc_of_comp_eq {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{w} i₁ i₂ j₁ j₂)
    {K : Type w} [Group K] {f₁ : G₁ →* K} {f₂ : G₂ →* K}
    (hf : i₁.IsCommutingSquare i₂ f₁ f₂) {Φ : G →* K}
    (hΦ₁ : Φ.comp j₁ = f₁) (hΦ₂ : Φ.comp j₂ = f₂) :
    Φ = h.desc f₁ f₂ hf :=
  (h.existsUnique f₁ f₂ hf).choose_spec.2 Φ ⟨hΦ₁, hΦ₂⟩

/-- Epimorphic uniqueness into any target group $K$ in universe $w$: if $(i_1, i_2, j_1, j_2)$ is a
universal pushout square of groups and $\Phi, \Psi : G \to^* K$ agree along $j_1$ and $j_2$, then
$\Phi = \Psi$. -/
theorem IsPushoutSquare.hom_ext_target {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{w} i₁ i₂ j₁ j₂)
    {K : Type w} [Group K] {Φ Ψ : G →* K}
    (h₁ : Φ.comp j₁ = Ψ.comp j₁) (h₂ : Φ.comp j₂ = Ψ.comp j₂) :
    Φ = Ψ := by
  have hf : i₁.IsCommutingSquare i₂ (Φ.comp j₁) (Φ.comp j₂) :=
    h.isCommutingSquare.comp Φ
  exact (h.eq_desc_of_comp_eq hf rfl rfl).trans
    (h.eq_desc_of_comp_eq hf h₁.symm h₂.symm).symm

end PushoutSquare

section IsoInvariance

universe w

private lemma symm_comp_eq_comp_symm {M N P Q : Type*}
    [MulOneClass M] [MulOneClass N] [MulOneClass P] [MulOneClass Q]
    {eM : M ≃* N} {eP : P ≃* Q} {f : M →* P} {g : N →* Q}
    (h : (eP : P →* Q).comp f = g.comp (eM : M →* N)) :
    (eP.symm : Q →* P).comp g = f.comp (eM.symm : N →* M) := by
  ext y
  apply eP.injective
  have hy : eP (f (eM.symm y)) = g (eM (eM.symm y)) := DFunLike.congr_fun h (eM.symm y)
  change eP (eP.symm (g y)) = eP (f (eM.symm y))
  rw [eP.apply_symm_apply, hy, eM.apply_symm_apply]

variable {G₀ G₁ G₂ G G₀' G₁' G₂' G' : Type*}
  [Group G₀] [Group G₁] [Group G₂] [Group G]
  [Group G₀'] [Group G₁'] [Group G₂'] [Group G']

/-- Transfer of `Group.IsPushoutSquare` across compatible group isomorphisms $e_0 : G_0 \simeq^*
G'_0$, $e_1 : G_1 \simeq^* G'_1$, $e_2 : G_2 \simeq^* G'_2$, and $e : G \simeq^* G'$ on the four
vertices. -/
theorem IsPushoutSquare.of_mulEquiv
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    {i₁' : G₀' →* G₁'} {i₂' : G₀' →* G₂'} {j₁' : G₁' →* G'} {j₂' : G₂' →* G'}
    {e₀ : G₀ ≃* G₀'} {e₁ : G₁ ≃* G₁'} {e₂ : G₂ ≃* G₂'} {e : G ≃* G'}
    (hi₁ : (e₁ : G₁ →* G₁').comp i₁ = i₁'.comp (e₀ : G₀ →* G₀'))
    (hi₂ : (e₂ : G₂ →* G₂').comp i₂ = i₂'.comp (e₀ : G₀ →* G₀'))
    (hj₁ : (e : G →* G').comp j₁ = j₁'.comp (e₁ : G₁ →* G₁'))
    (hj₂ : (e : G →* G').comp j₂ = j₂'.comp (e₂ : G₂ →* G₂'))
    (h : IsPushoutSquare.{w} i₁ i₂ j₁ j₂) :
    IsPushoutSquare.{w} i₁' i₂' j₁' j₂' := by
  have hcomm' : i₁'.IsCommutingSquare i₂' j₁' j₂' := by
    rw [MonoidHom.isCommutingSquare_iff]
    apply e₀.comp_left_injective
    dsimp only
    calc (j₁'.comp i₁').comp (e₀ : G₀ →* G₀')
        = j₁'.comp (i₁'.comp e₀) := MonoidHom.comp_assoc _ _ _
      _ = j₁'.comp ((e₁ : G₁ →* G₁').comp i₁) := by rw [← hi₁]
      _ = (j₁'.comp e₁).comp i₁ := (MonoidHom.comp_assoc _ _ _).symm
      _ = ((e : G →* G').comp j₁).comp i₁ := by rw [← hj₁]
      _ = (e : G →* G').comp (j₁.comp i₁) := MonoidHom.comp_assoc _ _ _
      _ = (e : G →* G').comp (j₂.comp i₂) := by rw [h.w]
      _ = ((e : G →* G').comp j₂).comp i₂ := (MonoidHom.comp_assoc _ _ _).symm
      _ = (j₂'.comp e₂).comp i₂ := by rw [hj₂]
      _ = j₂'.comp ((e₂ : G₂ →* G₂').comp i₂) := MonoidHom.comp_assoc _ _ _
      _ = j₂'.comp (i₂'.comp e₀) := by rw [hi₂]
      _ = (j₂'.comp i₂').comp (e₀ : G₀ →* G₀') := (MonoidHom.comp_assoc _ _ _).symm
  refine ⟨hcomm', fun {K} _ f₁' f₂' hf' ↦ ?_⟩
  have hf : i₁.IsCommutingSquare i₂ (f₁'.comp e₁) (f₂'.comp e₂) :=
    calc (f₁'.comp (e₁ : G₁ →* G₁')).comp i₁
        = f₁'.comp ((e₁ : G₁ →* G₁').comp i₁) := MonoidHom.comp_assoc _ _ _
      _ = f₁'.comp (i₁'.comp e₀) := by rw [hi₁]
      _ = (f₁'.comp i₁').comp e₀ := (MonoidHom.comp_assoc _ _ _).symm
      _ = (f₂'.comp i₂').comp e₀ := by rw [hf'.w]
      _ = f₂'.comp (i₂'.comp e₀) := MonoidHom.comp_assoc _ _ _
      _ = f₂'.comp ((e₂ : G₂ →* G₂').comp i₂) := by rw [← hi₂]
      _ = (f₂'.comp (e₂ : G₂ →* G₂')).comp i₂ := (MonoidHom.comp_assoc _ _ _).symm
  let Φ : G →* K := h.desc (f₁'.comp e₁) (f₂'.comp e₂) hf
  refine ⟨Φ.comp (e.symm : G' →* G), ⟨?_, ?_⟩, fun Ψ' ⟨hΨ₁', hΨ₂'⟩ ↦ ?_⟩
  · apply e₁.comp_left_injective
    dsimp only
    calc ((Φ.comp (e.symm : G' →* G)).comp j₁').comp (e₁ : G₁ →* G₁')
        = (Φ.comp (e.symm : G' →* G)).comp (j₁'.comp e₁) := MonoidHom.comp_assoc _ _ _
      _ = (Φ.comp (e.symm : G' →* G)).comp ((e : G →* G').comp j₁) := by rw [← hj₁]
      _ = (Φ.comp ((e.symm : G' →* G).comp e)).comp j₁ := by simp only [MonoidHom.comp_assoc]
      _ = Φ.comp j₁ := by rw [e.toMonoidHom_symm_comp_toMonoidHom, MonoidHom.comp_id]
      _ = f₁'.comp e₁ := h.desc_comp_left _ _ hf
  · apply e₂.comp_left_injective
    dsimp only
    calc ((Φ.comp (e.symm : G' →* G)).comp j₂').comp (e₂ : G₂ →* G₂')
        = (Φ.comp (e.symm : G' →* G)).comp (j₂'.comp e₂) := MonoidHom.comp_assoc _ _ _
      _ = (Φ.comp (e.symm : G' →* G)).comp ((e : G →* G').comp j₂) := by rw [← hj₂]
      _ = (Φ.comp ((e.symm : G' →* G).comp e)).comp j₂ := by simp only [MonoidHom.comp_assoc]
      _ = Φ.comp j₂ := by rw [e.toMonoidHom_symm_comp_toMonoidHom, MonoidHom.comp_id]
      _ = f₂'.comp e₂ := h.desc_comp_right _ _ hf
  · have hΨ₁ : (Ψ'.comp (e : G →* G')).comp j₁ = f₁'.comp e₁ := by
      rw [MonoidHom.comp_assoc, hj₁, ← MonoidHom.comp_assoc, hΨ₁']
    have hΨ₂ : (Ψ'.comp (e : G →* G')).comp j₂ = f₂'.comp e₂ := by
      rw [MonoidHom.comp_assoc, hj₂, ← MonoidHom.comp_assoc, hΨ₂']
    have hΨ : Ψ'.comp (e : G →* G') = Φ := h.eq_desc_of_comp_eq hf hΨ₁ hΨ₂
    calc Ψ' = (Ψ'.comp (e : G →* G')).comp (e.symm : G' →* G) := by
          rw [MonoidHom.comp_assoc, e.toMonoidHom_comp_toMonoidHom_symm, MonoidHom.comp_id]
      _ = Φ.comp (e.symm : G' →* G) := by rw [hΨ]

/-- Equivalence of `Group.IsPushoutSquare` across compatible group isomorphisms on the four
vertices. -/
theorem IsPushoutSquare.congr_iff
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    {i₁' : G₀' →* G₁'} {i₂' : G₀' →* G₂'} {j₁' : G₁' →* G'} {j₂' : G₂' →* G'}
    {e₀ : G₀ ≃* G₀'} {e₁ : G₁ ≃* G₁'} {e₂ : G₂ ≃* G₂'} {e : G ≃* G'}
    (hi₁ : (e₁ : G₁ →* G₁').comp i₁ = i₁'.comp (e₀ : G₀ →* G₀'))
    (hi₂ : (e₂ : G₂ →* G₂').comp i₂ = i₂'.comp (e₀ : G₀ →* G₀'))
    (hj₁ : (e : G →* G').comp j₁ = j₁'.comp (e₁ : G₁ →* G₁'))
    (hj₂ : (e : G →* G').comp j₂ = j₂'.comp (e₂ : G₂ →* G₂')) :
    IsPushoutSquare.{w} i₁ i₂ j₁ j₂ ↔ IsPushoutSquare.{w} i₁' i₂' j₁' j₂' :=
  ⟨fun h ↦ h.of_mulEquiv hi₁ hi₂ hj₁ hj₂,
    fun h' ↦ h'.of_mulEquiv (symm_comp_eq_comp_symm hi₁) (symm_comp_eq_comp_symm hi₂)
      (symm_comp_eq_comp_symm hj₁) (symm_comp_eq_comp_symm hj₂)⟩

end IsoInvariance

section DescSelf

universe u

variable {G₀ G₁ G₂ : Type*} {G : Type u} [Group G₀] [Group G₁] [Group G₂] [Group G]

/-- Descending the canonical pushout cocone `(j₁, j₂)` along itself yields `MonoidHom.id G`. -/
@[simp, grind =]
lemma IsPushoutSquare.desc_self {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) :
    h.desc j₁ j₂ h.isCommutingSquare = MonoidHom.id G :=
  (h.eq_desc_of_comp_eq h.isCommutingSquare (MonoidHom.id_comp j₁) (MonoidHom.id_comp j₂)).symm

end DescSelf

section UniversalPushoutEquiv

universe u

variable {G₀ G₁ G₂ : Type*} {G G' : Type u}
  [Group G₀] [Group G₁] [Group G₂] [Group G] [Group G']

/-- Canonical group isomorphism $G \simeq^* G'$ between the apex groups of any two universal
pushout squares $(i_1, i_2, j_1, j_2)$ and $(i_1, i_2, j'_1, j'_2)$ over the same span
$(i_1, i_2)$. -/
noncomputable def IsPushoutSquare.mulEquiv {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} {j₁' : G₁ →* G'} {j₂' : G₂ →* G'}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂)
    (h' : IsPushoutSquare.{u} i₁ i₂ j₁' j₂') : G ≃* G' :=
  MonoidHom.toMulEquiv
    (h.desc j₁' j₂' h'.isCommutingSquare)
    (h'.desc j₁ j₂ h.isCommutingSquare)
    (h.hom_ext_target
      (by rw [MonoidHom.comp_assoc, desc_comp_left, desc_comp_left, MonoidHom.id_comp])
      (by rw [MonoidHom.comp_assoc, desc_comp_right, desc_comp_right, MonoidHom.id_comp]))
    (h'.hom_ext_target
      (by rw [MonoidHom.comp_assoc, desc_comp_left, desc_comp_left, MonoidHom.id_comp])
      (by rw [MonoidHom.comp_assoc, desc_comp_right, desc_comp_right, MonoidHom.id_comp]))

/-- Explicit equational unfolding of `Group.IsPushoutSquare.mulEquiv`. -/
lemma IsPushoutSquare.mulEquiv_def {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} {j₁' : G₁ →* G'} {j₂' : G₂ →* G'}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂)
    (h' : IsPushoutSquare.{u} i₁ i₂ j₁' j₂') :
    h.mulEquiv h' = MonoidHom.toMulEquiv
      (h.desc j₁' j₂' h'.isCommutingSquare)
      (h'.desc j₁ j₂ h.isCommutingSquare)
      (h.hom_ext_target
        (by rw [MonoidHom.comp_assoc, desc_comp_left, desc_comp_left, MonoidHom.id_comp])
        (by rw [MonoidHom.comp_assoc, desc_comp_right, desc_comp_right, MonoidHom.id_comp]))
      (h'.hom_ext_target
        (by rw [MonoidHom.comp_assoc, desc_comp_left, desc_comp_left, MonoidHom.id_comp])
        (by rw [MonoidHom.comp_assoc, desc_comp_right, desc_comp_right, MonoidHom.id_comp])) :=
  rfl

/-- The underlying monoid homomorphism of `h.mulEquiv h'` is
`h.desc j₁' j₂' h'.isCommutingSquare`. -/
lemma IsPushoutSquare.mulEquiv_toMonoidHom {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} {j₁' : G₁ →* G'} {j₂' : G₂ →* G'}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂)
    (h' : IsPushoutSquare.{u} i₁ i₂ j₁' j₂') :
    (h.mulEquiv h').toMonoidHom = h.desc j₁' j₂' h'.isCommutingSquare :=
  rfl

/-- Precomposing `h.mulEquiv h'` with the left leg `j₁` yields `j₁'`. -/
@[simp, grind =]
lemma IsPushoutSquare.mulEquiv_comp_left {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} {j₁' : G₁ →* G'} {j₂' : G₂ →* G'}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂)
    (h' : IsPushoutSquare.{u} i₁ i₂ j₁' j₂') :
    (h.mulEquiv h' : G →* G').comp j₁ = j₁' :=
  h.desc_comp_left j₁' j₂' h'.isCommutingSquare

/-- Precomposing `h.mulEquiv h'` with the right leg `j₂` yields `j₂'`. -/
@[simp, grind =]
lemma IsPushoutSquare.mulEquiv_comp_right {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} {j₁' : G₁ →* G'} {j₂' : G₂ →* G'}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂)
    (h' : IsPushoutSquare.{u} i₁ i₂ j₁' j₂') :
    (h.mulEquiv h' : G →* G').comp j₂ = j₂' :=
  h.desc_comp_right j₁' j₂' h'.isCommutingSquare

/-- Evaluating `h.mulEquiv h'` on an element `j₁ x` from the left factor yields `j₁' x`. -/
@[simp, grind =]
lemma IsPushoutSquare.mulEquiv_apply_left {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} {j₁' : G₁ →* G'} {j₂' : G₂ →* G'}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂)
    (h' : IsPushoutSquare.{u} i₁ i₂ j₁' j₂') (x : G₁) :
    h.mulEquiv h' (j₁ x) = j₁' x :=
  h.desc_apply_left j₁' j₂' h'.isCommutingSquare x

/-- Evaluating `h.mulEquiv h'` on an element `j₂ y` from the right factor yields `j₂' y`. -/
@[simp, grind =]
lemma IsPushoutSquare.mulEquiv_apply_right {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} {j₁' : G₁ →* G'} {j₂' : G₂ →* G'}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂)
    (h' : IsPushoutSquare.{u} i₁ i₂ j₁' j₂') (y : G₂) :
    h.mulEquiv h' (j₂ y) = j₂' y :=
  h.desc_apply_right j₁' j₂' h'.isCommutingSquare y

/-- Evaluating `(h.mulEquiv h').symm` on an element `j₁' x` yields `j₁ x`. -/
@[simp, grind =]
lemma IsPushoutSquare.mulEquiv_symm_apply_left {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} {j₁' : G₁ →* G'} {j₂' : G₂ →* G'}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂)
    (h' : IsPushoutSquare.{u} i₁ i₂ j₁' j₂') (x : G₁) :
    (h.mulEquiv h').symm (j₁' x) = j₁ x :=
  h'.desc_apply_left j₁ j₂ h.isCommutingSquare x

/-- Evaluating `(h.mulEquiv h').symm` on an element `j₂' y` yields `j₂ y`. -/
@[simp, grind =]
lemma IsPushoutSquare.mulEquiv_symm_apply_right {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} {j₁' : G₁ →* G'} {j₂' : G₂ →* G'}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂)
    (h' : IsPushoutSquare.{u} i₁ i₂ j₁' j₂') (y : G₂) :
    (h.mulEquiv h').symm (j₂' y) = j₂ y :=
  h'.desc_apply_right j₁ j₂ h.isCommutingSquare y

/-- Symmetry of the canonical pushout apex isomorphism `Group.IsPushoutSquare.mulEquiv`. -/
theorem IsPushoutSquare.mulEquiv_symm {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} {j₁' : G₁ →* G'} {j₂' : G₂ →* G'}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂)
    (h' : IsPushoutSquare.{u} i₁ i₂ j₁' j₂') :
    (h.mulEquiv h').symm = h'.mulEquiv h :=
  rfl

end UniversalPushoutEquiv

section MulEquivRefl

universe u

variable {G₀ G₁ G₂ : Type*} {G : Type u} [Group G₀] [Group G₁] [Group G₂] [Group G]

/-- Comparing a universal pushout square with itself via `Group.IsPushoutSquare.mulEquiv` yields
the identity group isomorphism `MulEquiv.refl`. -/
@[simp]
theorem IsPushoutSquare.mulEquiv_refl {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) :
    h.mulEquiv h = MulEquiv.refl G := by
  apply MulEquiv.toMonoidHom_injective
  rw [mulEquiv_toMonoidHom, desc_self]
  rfl

end MulEquivRefl

section IdentityAndWitnesses

universe w

/-- On any group $G$, four copies of the identity homomorphism form a universal pushout square of
groups. -/
theorem isPushoutSquare_id (G : Type*) [Group G] :
    IsPushoutSquare.{w} (MonoidHom.id G) (MonoidHom.id G)
      (MonoidHom.id G) (MonoidHom.id G) :=
  ⟨rfl, fun f₁ _ hf ↦
    ⟨f₁, ⟨f₁.comp_id, by simpa using hf.w⟩, fun _ ⟨hΨ₁, _⟩ ↦ by simpa using hΨ₁⟩⟩

/-- On any nontrivial group $G$, the commuting square $(1, 1, \mathrm{id}_G, \mathrm{id}_G)$ fails
to be a universal pushout square of groups. -/
theorem not_isPushoutSquare_one_id {G : Type w} [Group G] [Nontrivial G] :
    ¬ IsPushoutSquare.{w} (1 : G →* G) (1 : G →* G)
        (MonoidHom.id G) (MonoidHom.id G) := by
  intro h
  obtain ⟨Φ, ⟨hΦ₁, hΦ₂⟩, -⟩ := h.existsUnique (MonoidHom.id G) 1 rfl
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg (DFunLike.congr_fun (hΦ₁.symm.trans hΦ₂) g)

/-- Non-vacuity witness: there exists a nontrivial group carrying a universal pushout square of
endomorphisms via the identity square. -/
theorem exists_nontrivial_isPushoutSquare_id :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (i₁ i₂ j₁ j₂ : G →* G),
      IsPushoutSquare.{w} i₁ i₂ j₁ j₂ := by
  have hZ : Nontrivial (Multiplicative ℤ) :=
    ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩
  exact ⟨Multiplicative ℤ, inferInstance, hZ,
    MonoidHom.id _, MonoidHom.id _, MonoidHom.id _, MonoidHom.id _,
    isPushoutSquare_id (Multiplicative ℤ)⟩

/-- Non-tautology witness: there exists a nontrivial group carrying a commuting square of
endomorphisms that fails `Group.IsPushoutSquare`. -/
theorem exists_nontrivial_not_isPushoutSquare_one_id :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (i₁ i₂ j₁ j₂ : G →* G),
      ¬ IsPushoutSquare.{0} i₁ i₂ j₁ j₂ := by
  have hZ : Nontrivial (Multiplicative ℤ) :=
    ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩
  exact ⟨Multiplicative ℤ, inferInstance, hZ,
    1, 1, MonoidHom.id _, MonoidHom.id _, not_isPushoutSquare_one_id⟩

end IdentityAndWitnesses

section PushoutGeneration

universe u

variable {G₀ G₁ G₂ : Type*} {G : Type u} [Group G₀] [Group G₁] [Group G₂] [Group G]

/-- Every universal pushout square of groups $(i_1, i_2, j_1, j_2)$ (at the universe $u$ of the
apex group $G$) is generated by the images of its cocone legs:
$j_1.\mathrm{range} \sqcup j_2.\mathrm{range} = \top$. -/
theorem IsPushoutSquare.sup_range_eq_top {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) :
    j₁.range ⊔ j₂.range = ⊤ := by
  let S : Subgroup G := j₁.range ⊔ j₂.range
  let f₁ : G₁ →* S := j₁.codRestrict S fun x ↦ Subgroup.mem_sup_left ⟨x, rfl⟩
  let f₂ : G₂ →* S := j₂.codRestrict S fun y ↦ Subgroup.mem_sup_right ⟨y, rfl⟩
  have hf : i₁.IsCommutingSquare i₂ f₁ f₂ :=
    MonoidHom.ext fun g₀ ↦ Subtype.ext (h.isCommutingSquare.apply_eq g₀)
  let Φ : G →* S := h.desc f₁ f₂ hf
  have hsub₁ : (S.subtype.comp Φ).comp j₁ = (MonoidHom.id G).comp j₁ :=
    MonoidHom.ext fun x ↦ congrArg Subtype.val (h.desc_apply_left f₁ f₂ hf x)
  have hsub₂ : (S.subtype.comp Φ).comp j₂ = (MonoidHom.id G).comp j₂ :=
    MonoidHom.ext fun y ↦ congrArg Subtype.val (h.desc_apply_right f₁ f₂ hf y)
  have hid : S.subtype.comp Φ = MonoidHom.id G :=
    h.hom_ext_target hsub₁ hsub₂
  rw [eq_top_iff]
  intro g _
  have hg : (Φ g : G) = g := DFunLike.congr_fun hid g
  exact hg ▸ (Φ g).property

/-- Universe-independent epimorphic uniqueness out of the apex $G$ of a universal pushout square of
groups: any two monoid homomorphisms $\Phi, \Psi : G \to^* M$ into an arbitrary monoid $M$ agreeing
along $j_1$ and $j_2$ are equal. -/
theorem IsPushoutSquare.hom_ext {M : Type*} [Monoid M] {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂)
    {Φ Ψ : G →* M} (h₁ : Φ.comp j₁ = Ψ.comp j₁) (h₂ : Φ.comp j₂ = Ψ.comp j₂) :
    Φ = Ψ :=
  MonoidHom.ext_of_sup_range_eq_top h.sup_range_eq_top h₁ h₂

end PushoutGeneration

section MonoidTarget

universe w

variable {G₀ G₁ G₂ G : Type*} [Group G₀] [Group G₁] [Group G₂] [Group G]

/-- Factoring a commuting cocone out of groups into a monoid $M$ through the unit group $M^\times$
via `MonoidHom.toHomUnits` preserves commutativity. -/
theorem isCommutingSquare_toHomUnits {M : Type*} [Monoid M]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {f₁ : G₁ →* M} {f₂ : G₂ →* M}
    (hf : i₁.IsCommutingSquare i₂ f₁ f₂) :
    i₁.IsCommutingSquare i₂ f₁.toHomUnits f₂.toHomUnits :=
  MonoidHom.ext fun x ↦ Units.ext (hf.apply_eq x)

/-- Induced monoid homomorphism $G \to^* M$ descending a commuting cocone
$(f_1 : G_1 \to^* M, f_2 : G_2 \to^* M)$ into an arbitrary monoid $M$ in universe $w$ by factoring
through the unit group $M^\times$. -/
noncomputable def IsPushoutSquare.descMonoid {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{w} i₁ i₂ j₁ j₂)
    {M : Type w} [Monoid M] (f₁ : G₁ →* M) (f₂ : G₂ →* M)
    (hf : i₁.IsCommutingSquare i₂ f₁ f₂) : G →* M :=
  (Units.coeHom M).comp (h.desc f₁.toHomUnits f₂.toHomUnits (isCommutingSquare_toHomUnits hf))

/-- Explicit equational unfolding of `Group.IsPushoutSquare.descMonoid`. -/
lemma IsPushoutSquare.descMonoid_def {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{w} i₁ i₂ j₁ j₂)
    {M : Type w} [Monoid M] (f₁ : G₁ →* M) (f₂ : G₂ →* M)
    (hf : i₁.IsCommutingSquare i₂ f₁ f₂) :
    h.descMonoid f₁ f₂ hf =
      (Units.coeHom M).comp
        (h.desc f₁.toHomUnits f₂.toHomUnits (isCommutingSquare_toHomUnits hf)) :=
  rfl

/-- Precomposing `h.descMonoid f₁ f₂ hf` with the left leg `j₁` recovers `f₁`. -/
@[simp, grind =]
lemma IsPushoutSquare.descMonoid_comp_left {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{w} i₁ i₂ j₁ j₂)
    {M : Type w} [Monoid M] (f₁ : G₁ →* M) (f₂ : G₂ →* M)
    (hf : i₁.IsCommutingSquare i₂ f₁ f₂) :
    (h.descMonoid f₁ f₂ hf).comp j₁ = f₁ :=
  MonoidHom.ext fun x ↦ congrArg Units.val
    (h.desc_apply_left f₁.toHomUnits f₂.toHomUnits (isCommutingSquare_toHomUnits hf) x)

/-- Precomposing `h.descMonoid f₁ f₂ hf` with the right leg `j₂` recovers `f₂`. -/
@[simp, grind =]
lemma IsPushoutSquare.descMonoid_comp_right {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{w} i₁ i₂ j₁ j₂)
    {M : Type w} [Monoid M] (f₁ : G₁ →* M) (f₂ : G₂ →* M)
    (hf : i₁.IsCommutingSquare i₂ f₁ f₂) :
    (h.descMonoid f₁ f₂ hf).comp j₂ = f₂ :=
  MonoidHom.ext fun y ↦ congrArg Units.val
    (h.desc_apply_right f₁.toHomUnits f₂.toHomUnits (isCommutingSquare_toHomUnits hf) y)

/-- Evaluating `h.descMonoid f₁ f₂ hf` on an element `j₁ x` from the left factor yields `f₁ x`. -/
@[simp, grind =]
lemma IsPushoutSquare.descMonoid_apply_left {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{w} i₁ i₂ j₁ j₂)
    {M : Type w} [Monoid M] (f₁ : G₁ →* M) (f₂ : G₂ →* M)
    (hf : i₁.IsCommutingSquare i₂ f₁ f₂) (x : G₁) :
    h.descMonoid f₁ f₂ hf (j₁ x) = f₁ x :=
  DFunLike.congr_fun (h.descMonoid_comp_left f₁ f₂ hf) x

/-- Evaluating `h.descMonoid f₁ f₂ hf` on an element `j₂ y` from the right factor yields `f₂ y`. -/
@[simp, grind =]
lemma IsPushoutSquare.descMonoid_apply_right {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{w} i₁ i₂ j₁ j₂)
    {M : Type w} [Monoid M] (f₁ : G₁ →* M) (f₂ : G₂ →* M)
    (hf : i₁.IsCommutingSquare i₂ f₁ f₂) (y : G₂) :
    h.descMonoid f₁ f₂ hf (j₂ y) = f₂ y :=
  DFunLike.congr_fun (h.descMonoid_comp_right f₁ f₂ hf) y

/-- Uniqueness characterization of `Group.IsPushoutSquare.descMonoid`: any monoid homomorphism
$\Phi : G \to^* M$ restricting to $(f_1, f_2)$ along $(j_1, j_2)$ equals `h.descMonoid f₁ f₂ hf`. -/
theorem IsPushoutSquare.eq_descMonoid_of_comp_eq {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{w} i₁ i₂ j₁ j₂)
    {M : Type w} [Monoid M] {f₁ : G₁ →* M} {f₂ : G₂ →* M}
    (hf : i₁.IsCommutingSquare i₂ f₁ f₂) {Φ : G →* M}
    (hΦ₁ : Φ.comp j₁ = f₁) (hΦ₂ : Φ.comp j₂ = f₂) :
    Φ = h.descMonoid f₁ f₂ hf := by
  have hΦu : Φ.toHomUnits =
      h.desc f₁.toHomUnits f₂.toHomUnits (isCommutingSquare_toHomUnits hf) :=
    h.eq_desc_of_comp_eq (isCommutingSquare_toHomUnits hf)
      (MonoidHom.ext fun x ↦ Units.ext (DFunLike.congr_fun hΦ₁ x))
      (MonoidHom.ext fun y ↦ Units.ext (DFunLike.congr_fun hΦ₂ y))
  exact MonoidHom.ext fun g ↦ congrArg (fun φ : G →* Mˣ ↦ (φ g : M)) hΦu

/-- Universal cocone factorization into an arbitrary monoid $M$ in universe $w$: every commuting
cocone $(f_1 : G_1 \to^* M, f_2 : G_2 \to^* M)$ out of a universal pushout square of groups factors
uniquely through $(j_1, j_2)$. -/
theorem IsPushoutSquare.existsUnique_monoidHom {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{w} i₁ i₂ j₁ j₂)
    {M : Type w} [Monoid M] (f₁ : G₁ →* M) (f₂ : G₂ →* M)
    (hf : i₁.IsCommutingSquare i₂ f₁ f₂) :
    ∃! Φ : G →* M, Φ.comp j₁ = f₁ ∧ Φ.comp j₂ = f₂ :=
  ⟨h.descMonoid f₁ f₂ hf, ⟨h.descMonoid_comp_left f₁ f₂ hf, h.descMonoid_comp_right f₁ f₂ hf⟩,
    fun _ ⟨h₁, h₂⟩ ↦ h.eq_descMonoid_of_comp_eq hf h₁ h₂⟩

end MonoidTarget

end Group
