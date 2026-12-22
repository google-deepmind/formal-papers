module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import TauCeti.Order.Lattice.Submodular

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import TauCeti.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Self-Sufficient Hulls, Finitely Generated Submodule Lattices, and Transcendence Submodularity

This module develops abstract Hrushovski self-sufficient hulls for submodular predimensions, the
lattice and finite-dimension infrastructure on finitely generated submodules, and submodularity of
transcendence degree across field composita and intersections:

- Self-sufficient elements (`TauCeti.IsSelfSufficient`) for predimensions on preorders and
  submodular functions on lattices, meet stability (`TauCeti.IsSelfSufficient.inf`), unique least
  minimizers (`TauCeti.IsSubmodular.existsUnique_isLeast_isMinOn_Ici`), and Hrushovski's canonical
  self-sufficient hull and closure operator (`TauCeti.IsSubmodular.selfSufficientHull`,
  `TauCeti.IsSubmodular.selfSufficientClosure`) on lattices with well-founded strict order.
- Lattice structure on `{P : Submodule R M // P.FG}` over commutative Noetherian rings
  (`Submodule.instOrderBotSubtypeFG`, `Submodule.instSemilatticeInfSubtypeFG`,
  `Submodule.instLatticeSubtypeFG`), natural-number finite dimension (`Submodule.fgDimNat`),
  well-foundedness of strict inclusion (`Submodule.instWellFoundedLTSubtypeFG`), and Grassmann
  modularity (`Submodule.fgDimNat_sup_add_inf`).
- Submodularity of transcendence degree across field composita and intersections
  (`IntermediateField.trdeg_sup_add_trdeg_inf_le`).

## Main declarations

- `TauCeti.IsSelfSufficient`, `TauCeti.IsSelfSufficient.inf`,
  `TauCeti.IsSubmodular.selfSufficientHull`, `TauCeti.IsSubmodular.selfSufficientClosure`:
  self-sufficient elements and Hrushovski's canonical hull closure operator for nonnegative
  integer-valued submodular predimensions.
- `Submodule.instOrderBotSubtypeFG`, `Submodule.instSemilatticeInfSubtypeFG`,
  `Submodule.instLatticeSubtypeFG`, `Submodule.instWellFoundedLTSubtypeFG`, `Submodule.fgDimNat`,
  `Submodule.fgDimNat_sup_add_inf`: well-founded lattice structure and modular $\mathbb{N}$-valued
  dimension on `{P : Submodule k V // P.FG}`.
- `IntermediateField.trdeg_sup_add_trdeg_inf_le`: submodularity of transcendence degree on
  `IntermediateField k M`.
-/

@[expose] public section

open scoped Cardinal

/-! ### Self-Sufficient Elements and Hrushovski Hull Closure Operators -/

namespace TauCeti

section SelfSufficientPreorder

variable {L G : Type*} [Preorder L] [Preorder G]

/-- An element $a$ of a preorder $L$ is *self-sufficient* (or *strong*) with respect to a
predimension $\delta : L \to G$ if $\delta(a) \le \delta(b)$ for every $b \ge a$. -/
def IsSelfSufficient (δ : L → G) (a : L) : Prop :=
  ∀ b : L, a ≤ b → δ a ≤ δ b

/-- Definitional equality for `TauCeti.IsSelfSufficient`. -/
lemma isSelfSufficient_def (δ : L → G) (a : L) :
    IsSelfSufficient δ a = ∀ b : L, a ≤ b → δ a ≤ δ b :=
  rfl

/-- Unfolding equivalence for `TauCeti.IsSelfSufficient`. -/
@[simp, grind =]
lemma isSelfSufficient_iff {δ : L → G} {a : L} :
    IsSelfSufficient δ a ↔ ∀ b : L, a ≤ b → δ a ≤ δ b :=
  Iff.rfl

/-- An element $a$ is self-sufficient for $\delta$ if and only if $a$ minimizes $\delta$ on the
principal upper set $\mathrm{Ici}\,a$. -/
lemma isSelfSufficient_iff_isMinOn_Ici {δ : L → G} {a : L} :
    IsSelfSufficient δ a ↔ IsMinOn δ (Set.Ici a) a :=
  Iff.rfl

end SelfSufficientPreorder

section SelfSufficientSubmodular

variable {L G : Type*} [Lattice L] [AddCommMonoid G] [Preorder G] [IsOrderedCancelAddMonoid G]
  {δ : L → G}

/-- If $\delta$ is submodular and $u$ is $\delta$-self-sufficient, then intersecting any $y \in L$
with $u$ does not increase $\delta$: $\delta(u \sqcap y) \le \delta(y)$. -/
theorem IsSelfSufficient.apply_inf_le (hδ : IsSubmodular δ) {u : L}
    (hu : IsSelfSufficient δ u) (y : L) :
    δ (u ⊓ y) ≤ δ y := by
  have hsup : δ u ≤ δ (u ⊔ y) := hu (u ⊔ y) le_sup_left
  have hsub : δ u + δ (u ⊓ y) ≤ δ u + δ y :=
    (add_le_add_left hsup (δ (u ⊓ y))).trans (hδ.apply u y)
  exact le_of_add_le_add_left hsub

/-- Meet stability of self-sufficiency: if $\delta$ is submodular and $a, b \in L$ are
$\delta$-self-sufficient, then $a \sqcap b$ is $\delta$-self-sufficient. -/
theorem IsSelfSufficient.inf (hδ : IsSubmodular δ) {a b : L}
    (ha : IsSelfSufficient δ a) (hb : IsSelfSufficient δ b) :
    IsSelfSufficient δ (a ⊓ b) := by
  intro c habc
  have heq : b ⊓ (a ⊓ c) = a ⊓ b := by
    calc b ⊓ (a ⊓ c)
      _ = (a ⊓ b) ⊓ c := by ac_rfl
      _ = a ⊓ b := inf_eq_left.mpr habc
  calc δ (a ⊓ b)
    _ = δ (b ⊓ (a ⊓ c)) := by rw [heq]
    _ ≤ δ (a ⊓ c) := hb.apply_inf_le hδ (a ⊓ c)
    _ ≤ δ c := ha.apply_inf_le hδ c

end SelfSufficientSubmodular

section SelfSufficientHull

variable {L : Type*} [Lattice L] [WellFoundedLT L] {δ : L → ℤ}

/-- On a lattice with well-founded strict order, every nonnegative integer-valued submodular
predimension $\delta : L \to \mathbb{Z}$ admits a unique least minimizer of $\delta$ over the
upper set $\mathrm{Ici}\,a$. -/
theorem IsSubmodular.existsUnique_isLeast_isMinOn_Ici (hδ : IsSubmodular δ)
    (hnonneg : ∀ x : L, 0 ≤ δ x) (a : L) :
    ∃! c : L, IsLeast {b : L | a ≤ b ∧ IsMinOn δ (Set.Ici a) b} c := by
  classical
  let S : Set ℕ := {n : ℕ | ∃ b : L, a ≤ b ∧ δ b = (n : ℤ)}
  have hS : S.Nonempty :=
    ⟨(δ a).toNat, a, le_rfl, (Int.toNat_of_nonneg (hnonneg a)).symm⟩
  obtain ⟨b₀, hab₀, hb₀_eq⟩ := Nat.find_spec hS
  have hb₀_min : IsMinOn δ (Set.Ici a) b₀ := by
    intro x (hax : a ≤ x)
    have hx_mem : (δ x).toNat ∈ S :=
      ⟨x, hax, (Int.toNat_of_nonneg (hnonneg x)).symm⟩
    have hfind : Nat.find hS ≤ (δ x).toNat := Nat.find_min' hS hx_mem
    have hcast : (Nat.find hS : ℤ) ≤ ((δ x).toNat : ℤ) := Int.ofNat_le.mpr hfind
    rwa [← hb₀_eq, Int.toNat_of_nonneg (hnonneg x)] at hcast
  let M : Set L := {b : L | a ≤ b ∧ IsMinOn δ (Set.Ici a) b}
  have hM : M.Nonempty := ⟨b₀, hab₀, hb₀_min⟩
  obtain ⟨c, hcM, hc_min⟩ := (wellFounded_lt (α := L)).has_min M hM
  have hc_least : IsLeast M c := by
    refine ⟨hcM, fun b hbM ↦ ?_⟩
    have hinf_mem : c ⊓ b ∈ M :=
      ⟨le_inf hcM.1 hbM.1,
        (hδ.isMinOn_sup_inf hcM.2 hbM.2
          (le_sup_of_le_left hcM.1) (le_inf hcM.1 hbM.1)).2⟩
    by_contra hnotle
    have hlt : c ⊓ b < c := lt_of_le_of_ne inf_le_left fun heq ↦ hnotle (inf_eq_left.mp heq)
    exact hc_min (c ⊓ b) hinf_mem hlt
  exact ⟨c, hc_least, fun c' hc' ↦ hc'.unique hc_least⟩

/-- Hrushovski's canonical self-sufficient hull of $a \in L$ with respect to a nonnegative
integer-valued submodular predimension $\delta : L \to \mathbb{Z}$, defined as the unique least
minimizer of $\delta$ on $\mathrm{Ici}\,a$. -/
noncomputable def IsSubmodular.selfSufficientHull (hδ : IsSubmodular δ)
    (hnonneg : ∀ x : L, 0 ≤ δ x) (a : L) : L :=
  (hδ.existsUnique_isLeast_isMinOn_Ici hnonneg a).choose

/-- Specification of `TauCeti.IsSubmodular.selfSufficientHull` as the least minimizer of $\delta$
on $\mathrm{Ici}\,a$. -/
theorem IsSubmodular.isLeast_isMinOn_selfSufficientHull (hδ : IsSubmodular δ)
    (hnonneg : ∀ x : L, 0 ≤ δ x) (a : L) :
    IsLeast {b : L | a ≤ b ∧ IsMinOn δ (Set.Ici a) b} (hδ.selfSufficientHull hnonneg a) :=
  (hδ.existsUnique_isLeast_isMinOn_Ici hnonneg a).choose_spec.1

/-- Extensivity of `TauCeti.IsSubmodular.selfSufficientHull`: $a$ lies below its hull. -/
theorem IsSubmodular.le_selfSufficientHull (hδ : IsSubmodular δ)
    (hnonneg : ∀ x : L, 0 ≤ δ x) (a : L) :
    a ≤ hδ.selfSufficientHull hnonneg a :=
  (hδ.isLeast_isMinOn_selfSufficientHull hnonneg a).1.1

/-- The self-sufficient hull of $a$ minimizes $\delta$ over $\mathrm{Ici}\,a$. -/
@[simp]
theorem IsSubmodular.isMinOn_Ici_selfSufficientHull (hδ : IsSubmodular δ)
    (hnonneg : ∀ x : L, 0 ≤ δ x) (a : L) :
    IsMinOn δ (Set.Ici a) (hδ.selfSufficientHull hnonneg a) :=
  (hδ.isLeast_isMinOn_selfSufficientHull hnonneg a).1.2

/-- The self-sufficient hull of any element $a \in L$ is $\delta$-self-sufficient. -/
theorem IsSubmodular.isSelfSufficient_selfSufficientHull (hδ : IsSubmodular δ)
    (hnonneg : ∀ x : L, 0 ≤ δ x) (a : L) :
    IsSelfSufficient δ (hδ.selfSufficientHull hnonneg a) := by
  intro b hcb
  exact hδ.isMinOn_Ici_selfSufficientHull hnonneg a
    ((hδ.le_selfSufficientHull hnonneg a).trans hcb)

/-- The self-sufficient hull of $a$ is the least $\delta$-self-sufficient element above $a$. -/
theorem IsSubmodular.isLeast_isSelfSufficient_selfSufficientHull (hδ : IsSubmodular δ)
    (hnonneg : ∀ x : L, 0 ≤ δ x) (a : L) :
    IsLeast {b : L | a ≤ b ∧ IsSelfSufficient δ b} (hδ.selfSufficientHull hnonneg a) := by
  set c := hδ.selfSufficientHull hnonneg a
  refine ⟨⟨hδ.le_selfSufficientHull hnonneg a, hδ.isSelfSufficient_selfSufficientHull hnonneg a⟩,
    fun b ⟨hab, hb⟩ ↦ ?_⟩
  have hinf_ge : a ≤ b ⊓ c := le_inf hab (hδ.le_selfSufficientHull hnonneg a)
  have hinf_le_c : δ (b ⊓ c) ≤ δ c := hb.apply_inf_le hδ c
  have hinf_min : IsMinOn δ (Set.Ici a) (b ⊓ c) :=
    fun x hax ↦ hinf_le_c.trans (hδ.isMinOn_Ici_selfSufficientHull hnonneg a hax)
  have hc_le_inf : c ≤ b ⊓ c :=
    (hδ.isLeast_isMinOn_selfSufficientHull hnonneg a).2 ⟨hinf_ge, hinf_min⟩
  exact hc_le_inf.trans inf_le_left

/-- Hrushovski's canonical closure operator on a lattice $L$ with well-founded strict order,
sending each $a \in L$ to its self-sufficient hull under a nonnegative integer-valued submodular
predimension $\delta : L \to \mathbb{Z}$, with closed elements exactly the $\delta$-self-sufficient
elements. -/
noncomputable def IsSubmodular.selfSufficientClosure (hδ : IsSubmodular δ)
    (hnonneg : ∀ x : L, 0 ≤ δ x) : ClosureOperator L :=
  ClosureOperator.ofPred
    (hδ.selfSufficientHull hnonneg)
    (IsSelfSufficient δ)
    (hδ.le_selfSufficientHull hnonneg)
    (hδ.isSelfSufficient_selfSufficientHull hnonneg)
    fun a _ hab hb ↦ (hδ.isLeast_isSelfSufficient_selfSufficientHull hnonneg a).2 ⟨hab, hb⟩

/-- Evaluation of `TauCeti.IsSubmodular.selfSufficientClosure` as the self-sufficient hull. -/
@[simp]
theorem IsSubmodular.selfSufficientClosure_apply (hδ : IsSubmodular δ)
    (hnonneg : ∀ x : L, 0 ≤ δ x) (a : L) :
    hδ.selfSufficientClosure hnonneg a = hδ.selfSufficientHull hnonneg a :=
  rfl

/-- Closed elements of `TauCeti.IsSubmodular.selfSufficientClosure` are the $\delta$-self-sufficient
elements. -/
@[simp]
theorem IsSubmodular.isClosed_selfSufficientClosure_iff (hδ : IsSubmodular δ)
    (hnonneg : ∀ x : L, 0 ≤ δ x) {a : L} :
    (hδ.selfSufficientClosure hnonneg).IsClosed a ↔ IsSelfSufficient δ a :=
  Iff.rfl

/-- The self-sufficient hull of an already $\delta$-self-sufficient element $a \in L$ is $a$
itself. -/
theorem IsSubmodular.selfSufficientHull_eq_self {a : L} (hδ : IsSubmodular δ)
    (hnonneg : ∀ x : L, 0 ≤ δ x) (ha : IsSelfSufficient δ a) :
    hδ.selfSufficientHull hnonneg a = a :=
  le_antisymm
    ((hδ.isLeast_isSelfSufficient_selfSufficientHull hnonneg a).2 ⟨le_rfl, ha⟩)
    (hδ.le_selfSufficientHull hnonneg a)

/-- `TauCeti.IsSubmodular.selfSufficientClosure` minimizes $\delta$ on $\mathrm{Ici}\,a$. -/
theorem IsSubmodular.isMinOn_selfSufficientClosure (hδ : IsSubmodular δ)
    (hnonneg : ∀ x : L, 0 ≤ δ x) (a : L) :
    IsMinOn δ (Set.Ici a) (hδ.selfSufficientClosure hnonneg a) :=
  hδ.isMinOn_Ici_selfSufficientHull hnonneg a

end SelfSufficientHull

end TauCeti

/-! ### Lattice and Dimension Infrastructure for Finitely Generated Submodules -/

namespace Submodule

section OrderBotFG

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- The poset of finitely generated submodules has $\bot$ as its least element. -/
instance instOrderBotSubtypeFG : OrderBot {P : Submodule R M // P.FG} where
  bot := ⟨⊥, Submodule.fg_bot⟩
  bot_le _ := Subtype.coe_le_coe.mp bot_le

/-- Underlying submodule of $\bot$ in `{P : Submodule R M // P.FG}`. -/
@[simp]
theorem coe_bot_fg : ((⊥ : {P : Submodule R M // P.FG}) : Submodule R M) = ⊥ :=
  rfl

/-- Underlying submodule of $P \sqcup Q$ in `{P : Submodule R M // P.FG}`. -/
@[simp]
theorem coe_sup_fg (P Q : {P : Submodule R M // P.FG}) :
    ((P ⊔ Q : {P : Submodule R M // P.FG}) : Submodule R M) = P.val ⊔ Q.val :=
  rfl

end OrderBotFG

section LatticeFG

variable {R M : Type*} [CommRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]

/-- Over a commutative Noetherian ring, intersections of finitely generated submodules are finitely
generated. -/
instance instSemilatticeInfSubtypeFG : SemilatticeInf {P : Submodule R M // P.FG} where
  inf P Q := ⟨P.val ⊓ Q.val, Submodule.FG.of_le P.property inf_le_left⟩
  inf_le_left _ _ := Subtype.coe_le_coe.mp inf_le_left
  inf_le_right _ _ := Subtype.coe_le_coe.mp inf_le_right
  le_inf _ _ _ hPQ hPS := Subtype.coe_le_coe.mp (le_inf hPQ hPS)

/-- Over a commutative Noetherian ring, finitely generated submodules form a lattice extending
`Submodule.instSemilatticeSupSubtypeFG` definitionally. -/
instance instLatticeSubtypeFG : Lattice {P : Submodule R M // P.FG} where
  toSemilatticeSup := Submodule.instSemilatticeSupSubtypeFG
  inf := instSemilatticeInfSubtypeFG.inf
  le_inf := instSemilatticeInfSubtypeFG.le_inf
  inf_le_left := instSemilatticeInfSubtypeFG.inf_le_left
  inf_le_right := instSemilatticeInfSubtypeFG.inf_le_right

example :
    (inferInstance : Lattice {P : Submodule R M // P.FG}).toSemilatticeSup =
      Submodule.instSemilatticeSupSubtypeFG :=
  rfl

/-- Underlying submodule of $P \sqcap Q$ in `{P : Submodule R M // P.FG}`. -/
@[simp]
theorem coe_inf_fg (P Q : {P : Submodule R M // P.FG}) :
    ((P ⊓ Q : {P : Submodule R M // P.FG}) : Submodule R M) = P.val ⊓ Q.val :=
  rfl

end LatticeFG

section DivisionRingFG

variable {k V : Type*} [DivisionRing k] [AddCommGroup V] [Module k V]

/-- Natural-number dimension of a finitely generated subspace $P \le V$ over a division ring $k$.
-/
noncomputable def fgDimNat (P : {P : Submodule k V // P.FG}) : ℕ :=
  Module.finrank k P.val

/-- Cardinal cast of `Submodule.fgDimNat` equals `Module.rank k P.val`. -/
@[simp]
theorem cast_fgDimNat (P : {P : Submodule k V // P.FG}) :
    (fgDimNat P : Cardinal) = Module.rank k P.val := by
  have : Module.Finite k P.val := Module.Finite.iff_fg.mpr P.property
  exact Module.finrank_eq_rank k P.val

/-- The zero submodule has natural-number dimension $0$. -/
@[simp]
theorem fgDimNat_bot : fgDimNat (⊥ : {P : Submodule k V // P.FG}) = 0 := by
  rw [← Nat.cast_inj (R := Cardinal), cast_fgDimNat, coe_bot_fg, rank_bot, Nat.cast_zero]

/-- Strict monotonicity of finite subspace dimension on `{P : Submodule k V // P.FG}`. -/
theorem fgDimNat_strictMono : StrictMono (fgDimNat (k := k) (V := V)) := by
  intro P Q hPQ
  have : FiniteDimensional k Q.val := Module.Finite.iff_fg.mpr Q.property
  exact Submodule.finrank_lt_finrank_of_lt hPQ

/-- Strict inclusion on `{P : Submodule k V // P.FG}` over a division ring is well-founded, via
strict monotonicity of finite dimension into $\mathbb{N}$. -/
instance instWellFoundedLTSubtypeFG : WellFoundedLT {P : Submodule k V // P.FG} :=
  Subrelation.wf (fun hPQ ↦ fgDimNat_strictMono hPQ)
    (InvImage.wf fgDimNat wellFounded_lt)

/-- Grassmann modular identity for `Submodule.fgDimNat` on finitely generated subspaces over a
commutative field: $\dim(P \sqcup Q) + \dim(P \sqcap Q) = \dim P + \dim Q$. -/
theorem fgDimNat_sup_add_inf {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (P Q : {P : Submodule K W // P.FG}) :
    fgDimNat (P ⊔ Q) + fgDimNat (P ⊓ Q) = fgDimNat P + fgDimNat Q := by
  have : FiniteDimensional K P.val := Module.Finite.iff_fg.mpr P.property
  have : FiniteDimensional K Q.val := Module.Finite.iff_fg.mpr Q.property
  exact Submodule.finrank_sup_add_finrank_inf_eq P.val Q.val

end DivisionRingFG

end Submodule

/-! ### Compositum Transcendence-Degree Submodularity -/

namespace IntermediateField

/-- Submodularity of transcendence degree across field composita and intersections: for any two
intermediate fields $K_1, K_2$ of a field extension $M / k$,
$\mathrm{trdeg}_k(K_1 \sqcup K_2) + \mathrm{trdeg}_k(K_1 \sqcap K_2) \le
\mathrm{trdeg}_k(K_1) + \mathrm{trdeg}_k(K_2)$. -/
theorem trdeg_sup_add_trdeg_inf_le {k M : Type*} [Field k] [Field M] [Algebra k M]
    (K₁ K₂ : IntermediateField k M) :
    Algebra.trdeg k ↥(K₁ ⊔ K₂) + Algebra.trdeg k ↥(K₁ ⊓ K₂) ≤
      Algebra.trdeg k K₁ + Algebra.trdeg k K₂ := by
  let L := ↥(K₁ ⊓ K₂)
  let E := ↥(K₁ ⊔ K₂)
  let i₁ : L →ₐ[k] K₁ := IntermediateField.inclusion inf_le_left
  let i₂ : L →ₐ[k] K₂ := IntermediateField.inclusion inf_le_right
  let j₁ : K₁ →ₐ[k] E := IntermediateField.inclusion le_sup_left
  let j₂ : K₂ →ₐ[k] E := IntermediateField.inclusion le_sup_right
  let _ : Algebra L K₂ := i₂.toRingHom.toAlgebra
  let _ : Algebra K₁ E := j₁.toRingHom.toAlgebra
  have : IsScalarTower k L K₂ := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k K₁ E := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis L K₂
  have halg_B : Algebra.IsAlgebraic (Algebra.adjoin L B) K₂ := by
    have h := hB.isAlgebraic
    rwa [Subtype.range_val] at h
  set S : Set E := j₂ '' B
  let R₀ : Subalgebra K₁ E := Algebra.adjoin K₁ S
  let F₀ : IntermediateField K₁ E := IntermediateField.adjoin K₁ S
  have hF₀_E : Algebra.IsAlgebraic F₀ E := by
    let E_alg : IntermediateField k E :=
      ((algebraicClosure F₀ E).restrictScalars K₁).restrictScalars k
    let M_alg : IntermediateField k M := E_alg.map (K₁ ⊔ K₂).val
    have hK₁_le : K₁ ≤ M_alg := by
      intro x hx
      refine ⟨j₁ ⟨x, hx⟩, ?_, rfl⟩
      change j₁ ⟨x, hx⟩ ∈ algebraicClosure F₀ E
      exact mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap (algebraMap K₁ F₀ ⟨x, hx⟩))
    have hK₂_le : K₂ ≤ M_alg := by
      intro x hx
      refine ⟨j₂ ⟨x, hx⟩, ?_, rfl⟩
      change j₂ ⟨x, hx⟩ ∈ algebraicClosure F₀ E
      rw [mem_algebraicClosure_iff]
      have hsub_F₀ : ∀ y ∈ Algebra.adjoin L B, j₂ y ∈ F₀ := by
        intro y hy
        refine Algebra.adjoin_induction ?_ ?_
          (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact F₀.add_mem ha hb)
          (fun _ _ _ _ ha hb ↦ by rw [map_mul]; exact F₀.mul_mem ha hb) hy
        · intro b hb
          exact IntermediateField.subset_adjoin K₁ S ⟨b, hb, rfl⟩
        · intro l
          change j₂ (i₂ l) ∈ F₀
          have hl : j₂ (i₂ l) = j₁ (i₁ l) := Subtype.ext rfl
          rw [hl]
          exact F₀.algebraMap_mem (i₁ l)
      let φ : Algebra.adjoin L B →+* F₀ :=
        (j₂.toRingHom.comp (Algebra.adjoin L B).val.toRingHom).codRestrict
          F₀.toSubring (fun z ↦ hsub_F₀ z.val z.property)
      have hφ_inj : Function.Injective φ := fun a b hab ↦
        Subtype.ext (j₂.injective (congrArg Subtype.val hab))
      obtain ⟨p, hp0, hp⟩ := halg_B.isAlgebraic ⟨x, hx⟩
      refine ⟨p.map φ,
        fun hp_map ↦ hp0 ((Polynomial.map_injective φ hφ_inj) (by simpa using hp_map)), ?_⟩
      have hcomp :
          (algebraMap F₀ E).comp φ = j₂.toRingHom.comp (Algebra.adjoin L B).val.toRingHom := by
        ext t; rfl
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
      change Polynomial.eval₂ (j₂.toRingHom.comp (Algebra.adjoin L B).val.toRingHom)
        (j₂.toRingHom ⟨x, hx⟩) p = 0
      rw [← Polynomial.hom_eval₂]
      have hp' : Polynomial.eval₂ (Algebra.adjoin L B).val.toRingHom ⟨x, hx⟩ p = 0 := hp
      rw [hp', map_zero]
    have hE_le : K₁ ⊔ K₂ ≤ M_alg := sup_le hK₁_le hK₂_le
    refine ⟨fun z ↦ ?_⟩
    rcases hE_le z.property with ⟨w, hw, hw_eq⟩
    obtain rfl : w = z := Subtype.val_injective hw_eq
    exact mem_algebraicClosure_iff.mp hw
  have htr_R₀ : Algebra.trdeg R₀ E = 0 := by
    open scoped IntermediateField.algebraAdjoinAdjoin in
    rw [← TauCeti.trdeg_eq_of_isAlgebraic_base (R := R₀) (S := F₀) (A := E)]
    exact trdeg_eq_zero
  let _ : Algebra.IsAlgebraic R₀ E := trdeg_eq_zero_iff.mp htr_R₀
  have hle : Algebra.trdeg K₁ E ≤ Algebra.trdeg L K₂ := by
    calc Algebra.trdeg K₁ E
      _ ≤ #S := Algebra.IsAlgebraic.trdeg_le_cardinalMk K₁ S
      _ ≤ #B := Cardinal.mk_image_le
      _ = Algebra.trdeg L K₂ := hB.cardinalMk_eq_trdeg
  calc Algebra.trdeg k E + Algebra.trdeg k L
    _ = (Algebra.trdeg k K₁ + Algebra.trdeg K₁ E) + Algebra.trdeg k L := by
      rw [← trdeg_add_eq k K₁ (A := E)]
    _ ≤ (Algebra.trdeg k K₁ + Algebra.trdeg L K₂) + Algebra.trdeg k L := by
      gcongr
    _ = Algebra.trdeg k K₁ + (Algebra.trdeg k L + Algebra.trdeg L K₂) := by ac_rfl
    _ = Algebra.trdeg k K₁ + Algebra.trdeg k K₂ := by
      rw [trdeg_add_eq k L (A := K₂)]

end IntermediateField
