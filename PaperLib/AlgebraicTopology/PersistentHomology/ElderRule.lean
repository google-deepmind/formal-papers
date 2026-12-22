module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Finite Exhaustive Submodule Filtrations and Elder-Rule Pairings

This module develops the basis-free linear-algebraic theory of finite exhaustive submodule
filtrations, step multiplicities, canonical entry steps of nonzero vectors, and birth-indexed and
death-indexed elder-rule pairings (including opposite-filtration death pairings) in `Submodule`.

For an $R$-module $M$ and $m \in \mathbb{N}$, `Submodule.FiniteFiltration R M m` bundles an order
homomorphism $F : \mathrm{Fin}(m + 1) \to_{\mathrm{o}} \mathrm{Submodule}\,R\,M$ with $F(0) = \bot$
and $F(\mathrm{last}\,m) = \top$, step multiplicities
$\mu_F(i) = \mathrm{finrank}_R F(i + 1) - \mathrm{finrank}_R F(i)$, expanded slots
`Submodule.FiniteFiltration.StepSlot`, restrictions, quotients, and products. Every $\gamma \neq 0$
has a unique entry step $i^*(\gamma) \in \mathrm{Fin}\,m$ with
$\gamma \in F(i^* + 1) \setminus F(i^*)$. Over a finite-dimensional vector space over a division
ring, step multiplicities telescope to $\mathrm{finrank}_K Z$, split additively across subspaces,
quotients, and products, and satisfy $1 \le \mu_F(i^*(\gamma))$. Finally,
`Submodule.BirthElderPairing` and `Submodule.DeathElderPairing` formalize elder-rule pairings,
direct sums, and opposite-filtration death pairings with a concrete 2D witness on
$\mathrm{Fin}\,2 \to \mathbb{Q}$.

## Main declarations

- `Submodule.FiniteFiltration`, `Submodule.FiniteFiltration.stepMultiplicity`,
  `Submodule.FiniteFiltration.StepSlot`, `Submodule.FiniteFiltration.restrict`,
  `Submodule.FiniteFiltration.quotient`, `Submodule.FiniteFiltration.prod`
- `Submodule.FiniteFiltration.sum_stepMultiplicity_eq_finrank`,
  `Submodule.FiniteFiltration.card_stepSlot`,
  `Submodule.FiniteFiltration.stepMultiplicity_eq_restrict_add_quotient`,
  `Submodule.FiniteFiltration.stepMultiplicity_prod`,
  `Submodule.FiniteFiltration.stepSlotProdEquiv`
- `Submodule.FiniteFiltration.existsUnique_mem_succ_notMem_castSucc`,
  `Submodule.FiniteFiltration.entryStep`, `Submodule.FiniteFiltration.entryStep_le_iff`,
  `Submodule.FiniteFiltration.stepMultiplicity_entryStep_pos`
- `Submodule.BirthElderPairing`, `Submodule.BirthElderPairing.pointFamily`,
  `Submodule.BirthElderPairing.directSum`, `Submodule.DeathElderPairing`,
  `Submodule.DeathElderPairing.pointFamily`, `Submodule.DeathElderPairing.directSum`
- `Submodule.FiniteFiltration.oppositePartnerIndex`,
  `Submodule.FiniteFiltration.lt_stepMultiplicity_restrict_iff`,
  `Submodule.DeathElderPairing.ofOppositeFiltration`,
  `Submodule.DeathElderPairing.exists_slot_ofOppositeFiltration_at_entryStep`,
  `Submodule.ratPlaneDeathElderPairing`
-/

@[expose] public section

namespace Submodule

/-! ### Finite exhaustive submodule filtrations -/

/-- A finite exhaustive submodule filtration of length $m \in \mathbb{N}$ on an $R$-module $M$,
bundling a monotone chain $F : \mathrm{Fin}(m + 1) \to_{\mathrm{o}} \mathrm{Submodule}\,R\,M$
with $F(0) = \bot$ and $F(\mathrm{last}\,m) = \top$. -/
@[ext]
structure FiniteFiltration (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] (m : ℕ) where
  /-- Underlying monotone chain $\mathrm{Fin}(m + 1) \to_{\mathrm{o}} \mathrm{Submodule}\,R\,M$. -/
  toOrderHom : Fin (m + 1) →o Submodule R M
  /-- The initial filtration stage is $\bot$. -/
  bot_eq : toOrderHom 0 = ⊥
  /-- The terminal filtration stage is $\top$. -/
  top_eq : toOrderHom (Fin.last m) = ⊤

namespace FiniteFiltration

section Semiring

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {m : ℕ}

/-- Function-like coercion evaluating a `Submodule.FiniteFiltration` on `Fin (m + 1)`. -/
instance instFunLike : FunLike (FiniteFiltration R M m) (Fin (m + 1)) (Submodule R M) where
  coe F := F.toOrderHom
  coe_injective := fun ⦃_ _⦄ h ↦ FiniteFiltration.ext (DFunLike.coe_injective h)

/-- Order-homomorphism class instance for `Submodule.FiniteFiltration`. -/
instance instOrderHomClass :
    OrderHomClass (FiniteFiltration R M m) (Fin (m + 1)) (Submodule R M) where
  map_rel F {_ _} h := F.toOrderHom.monotone h

/-- Coercion of `FiniteFiltration.mk f h₀ hₘ` as a function equals `f`. -/
@[simp] theorem coe_mk (f : Fin (m + 1) →o Submodule R M) (h₀ : f 0 = ⊥)
    (hₘ : f (Fin.last m) = ⊤) : ⇑(mk f h₀ hₘ) = f := rfl

/-- Coercion of `F.toOrderHom` equals coercion of `F`. -/
@[simp] theorem coe_toOrderHom (F : FiniteFiltration R M m) : ⇑F.toOrderHom = F := rfl

/-- Evaluation of `F.toOrderHom` at `k` equals `F k`. -/
@[simp] theorem toOrderHom_apply (F : FiniteFiltration R M m) (k : Fin (m + 1)) :
    F.toOrderHom k = F k := rfl

/-- Initial filtration stage `F 0 = ⊥`. -/
@[simp, grind =] theorem apply_zero (F : FiniteFiltration R M m) : F 0 = ⊥ := F.bot_eq

/-- Terminal filtration stage `F (Fin.last m) = ⊤`. -/
@[simp, grind =] theorem apply_last (F : FiniteFiltration R M m) : F (Fin.last m) = ⊤ := F.top_eq

/-- Every `Submodule.FiniteFiltration` is monotone non-decreasing on `Fin (m + 1)`. -/
theorem mono (F : FiniteFiltration R M m) : Monotone F := F.toOrderHom.monotone

/-- Existence of a length-$0$ exhaustive filtration forces $M$ to be a subsingleton. -/
theorem subsingleton_of_zero (F : FiniteFiltration R M 0) : Subsingleton M := by
  have hbt : (⊥ : Submodule R M) = ⊤ := by
    rw [← F.apply_zero, show (0 : Fin 1) = Fin.last 0 from rfl, F.apply_last]
  exact (Submodule.subsingleton_iff R).mp (subsingleton_of_bot_eq_top hbt)

/-- Step multiplicity $\mu_F(i) = \mathrm{finrank}_R F(i + 1) - \mathrm{finrank}_R F(i)$ of $F$ at
step $i \in \mathrm{Fin}\,m$. -/
noncomputable def stepMultiplicity (F : FiniteFiltration R M m) (i : Fin m) : ℕ :=
  Module.finrank R (F i.succ) - Module.finrank R (F i.castSucc)

/-- Definitional unfolding of `stepMultiplicity`. -/
theorem stepMultiplicity_def (F : FiniteFiltration R M m) (i : Fin m) :
    F.stepMultiplicity i = Module.finrank R (F i.succ) - Module.finrank R (F i.castSucc) := rfl

/-- Expanded elder-rule slot type $\Sigma_{i : \mathrm{Fin}\,m} \mathrm{Fin}(\mu_F(i))$. -/
abbrev StepSlot (F : FiniteFiltration R M m) : Type :=
  Σ i : Fin m, Fin (F.stepMultiplicity i)

/-- Restriction $F|_W$ of $F$ to a submodule $W \le M$, sending $k$ to
$(F\,k).\mathrm{comap}\,W.\mathrm{subtype}$. -/
def restrict (F : FiniteFiltration R M m) (W : Submodule R M) : FiniteFiltration R W m where
  toOrderHom :=
    { toFun := fun k ↦ (F k).comap W.subtype
      monotone' := fun _ _ hij ↦ Submodule.comap_mono (F.mono hij) }
  bot_eq := by change (F 0).comap W.subtype = ⊥; ext x; simp
  top_eq := by change (F (Fin.last m)).comap W.subtype = ⊤; ext x; simp

/-- Definitional unfolding of `FiniteFiltration.restrict`. -/
theorem restrict_def (F : FiniteFiltration R M m) (W : Submodule R M) :
    F.restrict W = ⟨⟨fun k ↦ (F k).comap W.subtype,
      fun _ _ hij ↦ Submodule.comap_mono (F.mono hij)⟩,
      (F.restrict W).bot_eq, (F.restrict W).top_eq⟩ := rfl

/-- Evaluation of `F.restrict W` at stage `k`. -/
@[simp, grind =] theorem restrict_apply (F : FiniteFiltration R M m) (W : Submodule R M)
    (k : Fin (m + 1)) : F.restrict W k = (F k).comap W.subtype := rfl

/-- Restricting $F$ to `⊤` leaves all step multiplicities unchanged. -/
@[simp, grind =] theorem stepMultiplicity_restrict_top (F : FiniteFiltration R M m) (i : Fin m) :
    (F.restrict (⊤ : Submodule R M)).stepMultiplicity i = F.stepMultiplicity i := by
  have hfin (k : Fin (m + 1)) :
      Module.finrank R (F.restrict (⊤ : Submodule R M) k) = Module.finrank R (F k) :=
    LinearEquiv.finrank_eq
      { toFun := fun x ↦ ⟨x.val.val, x.property⟩, map_add' := fun _ _ ↦ rfl, map_smul' :=
        fun _ _ ↦ rfl
        invFun := fun y ↦ ⟨⟨y.val, Submodule.mem_top⟩, y.property⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [stepMultiplicity_def, stepMultiplicity_def, hfin, hfin]

end Semiring

/-- Product filtration $F_1 \times F_2$ on $M_1 \times M_2$ over a semiring $R$, sending $k$ to
$(F_1\,k).\mathrm{prod}\,(F_2\,k)$. -/
def prod {R M₁ M₂ : Type*} [Semiring R] [AddCommMonoid M₁] [Module R M₁]
    [AddCommMonoid M₂] [Module R M₂] {m : ℕ}
    (F₁ : FiniteFiltration R M₁ m) (F₂ : FiniteFiltration R M₂ m) :
    FiniteFiltration R (M₁ × M₂) m where
  toOrderHom :=
    { toFun := fun k ↦ (F₁ k).prod (F₂ k)
      monotone' := fun _ _ hij ↦ Submodule.prod_mono (F₁.mono hij) (F₂.mono hij) }
  bot_eq := by change (F₁ 0).prod (F₂ 0) = ⊥; simp
  top_eq := by change (F₁ (Fin.last m)).prod (F₂ (Fin.last m)) = ⊤; simp

/-- Definitional unfolding of `FiniteFiltration.prod`. -/
theorem prod_def {R M₁ M₂ : Type*} [Semiring R] [AddCommMonoid M₁] [Module R M₁]
    [AddCommMonoid M₂] [Module R M₂] {m : ℕ}
    (F₁ : FiniteFiltration R M₁ m) (F₂ : FiniteFiltration R M₂ m) :
    F₁.prod F₂ = ⟨⟨fun k ↦ (F₁ k).prod (F₂ k),
      fun _ _ hij ↦ Submodule.prod_mono (F₁.mono hij) (F₂.mono hij)⟩,
      (F₁.prod F₂).bot_eq, (F₁.prod F₂).top_eq⟩ := rfl

/-- Evaluation of `F₁.prod F₂` at stage `k`. -/
@[simp, grind =] theorem prod_apply {R M₁ M₂ : Type*} [Semiring R] [AddCommMonoid M₁] [Module R M₁]
    [AddCommMonoid M₂] [Module R M₂] {m : ℕ}
    (F₁ : FiniteFiltration R M₁ m) (F₂ : FiniteFiltration R M₂ m) (k : Fin (m + 1)) :
    F₁.prod F₂ k = (F₁ k).prod (F₂ k) := rfl

/-- Quotient pushforward filtration $F / W$ on $M \mathbin{/} W$ over a ring $R$, sending $k$ to
$(F\,k).\mathrm{map}\,W.\mathrm{mkQ}$. -/
def quotient {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {m : ℕ}
    (F : FiniteFiltration R M m) (W : Submodule R M) : FiniteFiltration R (M ⧸ W) m where
  toOrderHom :=
    { toFun := fun k ↦ (F k).map W.mkQ
      monotone' := fun _ _ hij ↦ Submodule.map_mono (F.mono hij) }
  bot_eq := by change (F 0).map W.mkQ = ⊥; simp
  top_eq := by
    change (F (Fin.last m)).map W.mkQ = ⊤
    rw [F.apply_last, Submodule.map_top, Submodule.range_mkQ]

/-- Definitional unfolding of `FiniteFiltration.quotient`. -/
theorem quotient_def {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {m : ℕ}
    (F : FiniteFiltration R M m) (W : Submodule R M) :
    F.quotient W = ⟨⟨fun k ↦ (F k).map W.mkQ, fun _ _ hij ↦ Submodule.map_mono (F.mono hij)⟩,
      (F.quotient W).bot_eq, (F.quotient W).top_eq⟩ := rfl

/-- Evaluation of `F.quotient W` at stage `k`. -/
@[simp, grind =] theorem quotient_apply {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {m : ℕ}
    (F : FiniteFiltration R M m) (W : Submodule R M) (k : Fin (m + 1)) :
    F.quotient W k = (F k).map W.mkQ := rfl

/-! ### Telescoping dimension identities and step-multiplicity exactness -/

section DivisionRing

private theorem sum_sub_fin_aux :
    ∀ (m : ℕ) (g : Fin (m + 1) → ℕ), (∀ i : Fin m, g i.castSucc ≤ g i.succ) →
      (∑ i : Fin m, (g i.succ - g i.castSucc)) + g 0 = g (Fin.last m)
  | 0, _, _ => by simp
  | m + 1, g, hg => by
    have hsum := Fin.sum_univ_castSucc (fun i : Fin (m + 1) ↦ g i.succ - g i.castSucc)
    have hcomm (i : Fin m) : g i.castSucc.succ = g i.succ.castSucc :=
      congrArg g (Fin.succ_castSucc i).symm
    have hsum' : ∑ i : Fin m, (g i.castSucc.succ - g i.castSucc.castSucc) =
        ∑ i : Fin m, (g i.succ.castSucc - g i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hcomm i]
    have ih := sum_sub_fin_aux m (fun k ↦ g k.castSucc)
      (fun i ↦ by rw [← hcomm i]; exact hg i.castSucc)
    have hlast : g (Fin.last m).castSucc ≤ g (Fin.last (m + 1)) := hg (Fin.last m)
    have h0 : g (0 : Fin (m + 1)).castSucc = g 0 := rfl
    have hsucc : g (Fin.last m).succ = g (Fin.last (m + 1)) := rfl
    rw [hsum, hsum']; omega

variable {K Z : Type*} [DivisionRing K] [AddCommGroup Z] [Module K Z] {m : ℕ}

/-- Restricting $F$ to `⊥` annihilates all step multiplicities. -/
@[simp, grind =] theorem stepMultiplicity_restrict_bot (F : FiniteFiltration K Z m) (i : Fin m) :
    (F.restrict (⊥ : Submodule K Z)).stepMultiplicity i = 0 := by
  rw [stepMultiplicity_def, Module.finrank_zero_of_subsingleton,
    Module.finrank_zero_of_subsingleton]

variable [FiniteDimensional K Z]

/-- Along any finite submodule filtration $F$ of a finite-dimensional vector space $Z$ over a
division ring $K$, $\mathrm{finrank}_K F(i) \le \mathrm{finrank}_K F(i + 1)$ at step $i$. -/
theorem finrank_castSucc_le_succ (F : FiniteFiltration K Z m) (i : Fin m) :
    Module.finrank K (F i.castSucc) ≤ Module.finrank K (F i.succ) :=
  Submodule.finrank_mono (F.mono (Fin.castSucc_le_succ i))

/-- Additive rearrangement $\mathrm{finrank}_K F(i) + \mu_F(i) = \mathrm{finrank}_K F(i + 1)$. -/
theorem finrank_castSucc_add_stepMultiplicity (F : FiniteFiltration K Z m) (i : Fin m) :
    Module.finrank K (F i.castSucc) + F.stepMultiplicity i = Module.finrank K (F i.succ) :=
  Nat.add_sub_of_le (F.finrank_castSucc_le_succ i)

/-- Telescoping dimension identity: for any finite exhaustive submodule filtration $F$ of a
finite-dimensional vector space $Z$ over a division ring $K$,
$\sum_{i \in \mathrm{Fin}\,m} \mu_F(i) = \mathrm{finrank}_K Z$. -/
@[simp, grind =] theorem sum_stepMultiplicity_eq_finrank (F : FiniteFiltration K Z m) :
    ∑ i : Fin m, F.stepMultiplicity i = Module.finrank K Z := by
  have htel := sum_sub_fin_aux m (fun k ↦ Module.finrank K (F k)) F.finrank_castSucc_le_succ
  have h0 : Module.finrank K (F 0) = 0 := by rw [F.apply_zero, finrank_bot]
  have htop : Module.finrank K (F (Fin.last m)) = Module.finrank K Z := by
    rw [F.apply_last, finrank_top]
  simp only [← F.stepMultiplicity_def] at htel; omega

/-- Cardinality of `F.StepSlot` on a finite-dimensional vector space $Z$ over a division ring $K$
equals $\mathrm{finrank}_K Z$. -/
theorem card_stepSlot (F : FiniteFiltration K Z m) :
    Fintype.card F.StepSlot = Module.finrank K Z := by simp [StepSlot]

private theorem finrank_apply_eq_restrict_add_quotient (F : FiniteFiltration K Z m)
    (W : Submodule K Z) (k : Fin (m + 1)) :
    Module.finrank K (F k) =
      Module.finrank K (F.restrict W k) + Module.finrank K (F.quotient W k) := by
  let f : F k →ₗ[K] Z ⧸ W := W.mkQ.comp (F k).subtype
  have hrf : LinearMap.range f = F.quotient W k := by
    ext q; simp [f, quotient_apply, Submodule.mem_map]
  have hsub : (LinearMap.ker f).map (F k).subtype = (F.restrict W k).map W.subtype := by
    ext x; simp [f, restrict_apply, LinearMap.mem_ker, Submodule.Quotient.mk_eq_zero, and_comm]
  have hk : Module.finrank K (LinearMap.ker f) = Module.finrank K (F.restrict W k) := by
    rw [← Submodule.finrank_map_subtype_eq (F k) (LinearMap.ker f), hsub,
      Submodule.finrank_map_subtype_eq W (F.restrict W k)]
  have hr : Module.finrank K (LinearMap.range f) = Module.finrank K (F.quotient W k) := by rw [hrf]
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  omega

/-- Exactness of step multiplicities across $W \le Z$ and $Z \mathbin{/} W$ for a
finite-dimensional vector space $Z$ over a division ring $K$:
$\mu_F(i) = \mu_{F|_W}(i) + \mu_{F / W}(i)$. -/
theorem stepMultiplicity_eq_restrict_add_quotient (F : FiniteFiltration K Z m)
    (W : Submodule K Z) (i : Fin m) :
    F.stepMultiplicity i =
      (F.restrict W).stepMultiplicity i + (F.quotient W).stepMultiplicity i := by
  have h1 := F.finrank_apply_eq_restrict_add_quotient W i.succ
  have h2 := F.finrank_apply_eq_restrict_add_quotient W i.castSucc
  have hleR := (F.restrict W).finrank_castSucc_le_succ i
  have hleQ := (F.quotient W).finrank_castSucc_le_succ i
  rw [stepMultiplicity_def, stepMultiplicity_def, stepMultiplicity_def]; omega

/-- Restricting $F$ to $W \le Z$ cannot increase step multiplicities. -/
theorem stepMultiplicity_restrict_le (F : FiniteFiltration K Z m) (W : Submodule K Z) (i : Fin m) :
    (F.restrict W).stepMultiplicity i ≤ F.stepMultiplicity i := by
  have h := F.stepMultiplicity_eq_restrict_add_quotient W i; omega

/-- Pushing $F$ forward to $Z \mathbin{/} W$ cannot increase step multiplicities. -/
theorem stepMultiplicity_quotient_le (F : FiniteFiltration K Z m) (W : Submodule K Z) (i : Fin m) :
    (F.quotient W).stepMultiplicity i ≤ F.stepMultiplicity i := by
  have h := F.stepMultiplicity_eq_restrict_add_quotient W i; omega

/-- Monotonicity of restricted step multiplicities under $W_1 \le W_2$ inside a finite-dimensional
vector space $Z$ over a division ring $K$. -/
theorem stepMultiplicity_restrict_mono (F : FiniteFiltration K Z m) {W₁ W₂ : Submodule K Z}
    (hW : W₁ ≤ W₂) (i : Fin m) :
    (F.restrict W₁).stepMultiplicity i ≤ (F.restrict W₂).stepMultiplicity i := by
  let W₁' : Submodule K W₂ := W₁.comap W₂.subtype
  have heq (k : Fin (m + 1)) :
      Module.finrank K (F.restrict W₁ k) =
        Module.finrank K ((F.restrict W₂).restrict W₁' k) := by
    have hmap : (F.restrict W₁ k).map W₁.subtype =
        ((F.restrict W₂).restrict W₁' k).map (W₂.subtype.comp W₁'.subtype) := by
      ext x
      simp only [restrict_apply, Submodule.mem_map, Submodule.mem_comap,
        Submodule.coe_subtype, LinearMap.coe_comp, Function.comp_apply, W₁']
      exact ⟨fun ⟨⟨y, hy₁⟩, hyF, hyx⟩ ↦ ⟨⟨⟨y, hW hy₁⟩, hy₁⟩, hyF, hyx⟩,
        fun ⟨⟨⟨y, _⟩, hy₁⟩, hyF, hyx⟩ ↦ ⟨⟨y, hy₁⟩, hyF, hyx⟩⟩
    rw [← Submodule.finrank_map_subtype_eq W₁ (F.restrict W₁ k),
      ← Submodule.finrank_map_subtype_eq W₁' ((F.restrict W₂).restrict W₁' k),
      ← Submodule.finrank_map_subtype_eq W₂, ← Submodule.map_comp, hmap]
  simpa only [stepMultiplicity_def, heq] using (F.restrict W₂).stepMultiplicity_restrict_le W₁' i

end DivisionRing

section ProdDivisionRing

variable {K Z₁ Z₂ : Type*} [DivisionRing K]
  [AddCommGroup Z₁] [Module K Z₁] [FiniteDimensional K Z₁]
  [AddCommGroup Z₂] [Module K Z₂] [FiniteDimensional K Z₂] {m : ℕ}

/-- Step multiplicities of $F_1 \times F_2$ on finite-dimensional vector spaces $Z_1, Z_2$ over a
division ring $K$ split additively: $\mu_{F_1 \times F_2}(i) = \mu_{F_1}(i) + \mu_{F_2}(i)$. -/
@[simp, grind =] theorem stepMultiplicity_prod (F₁ : FiniteFiltration K Z₁ m)
    (F₂ : FiniteFiltration K Z₂ m) (i : Fin m) :
    (F₁.prod F₂).stepMultiplicity i = F₁.stepMultiplicity i + F₂.stepMultiplicity i := by
  have hfin (k : Fin (m + 1)) :
      Module.finrank K (F₁.prod F₂ k) = Module.finrank K (F₁ k) + Module.finrank K (F₂ k) := by
    let e : (F₁.prod F₂ k) ≃ₗ[K] (F₁ k × F₂ k) :=
      { toFun := fun x ↦ (⟨x.val.1, (Submodule.mem_prod.mp x.property).1⟩,
          ⟨x.val.2, (Submodule.mem_prod.mp x.property).2⟩)
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        invFun := fun y ↦ ⟨(y.1.val, y.2.val), Submodule.mem_prod.mpr ⟨y.1.property, y.2.property⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [e.finrank_eq, Module.finrank_prod]
  have h1 := hfin i.succ
  have h2 := hfin i.castSucc
  have hle₁ := F₁.finrank_castSucc_le_succ i
  have hle₂ := F₂.finrank_castSucc_le_succ i
  rw [stepMultiplicity_def, stepMultiplicity_def, stepMultiplicity_def]; omega

/-- Canonical equivalence between `(F₁.prod F₂).StepSlot` and `F₁.StepSlot ⊕ F₂.StepSlot` for
finite-dimensional vector spaces $Z_1, Z_2$ over a division ring $K$, preserving
$i \in \mathrm{Fin}\,m$. -/
noncomputable def stepSlotProdEquiv (F₁ : FiniteFiltration K Z₁ m) (F₂ : FiniteFiltration K Z₂ m) :
    (F₁.prod F₂).StepSlot ≃ F₁.StepSlot ⊕ F₂.StepSlot :=
  (Equiv.sigmaCongrRight fun i ↦
    (finCongr (stepMultiplicity_prod F₁ F₂ i)).trans finSumFinEquiv.symm).trans
    (Equiv.sigmaSumDistrib _ _)

/-- Definitional unfolding of `stepSlotProdEquiv`. -/
theorem stepSlotProdEquiv_def (F₁ : FiniteFiltration K Z₁ m) (F₂ : FiniteFiltration K Z₂ m) :
    stepSlotProdEquiv F₁ F₂ =
      (Equiv.sigmaCongrRight fun i ↦
        (finCongr (stepMultiplicity_prod F₁ F₂ i)).trans finSumFinEquiv.symm).trans
        (Equiv.sigmaSumDistrib _ _) := rfl

/-- Step preservation of `(stepSlotProdEquiv F₁ F₂).symm`. -/
@[simp, grind =] theorem stepSlotProdEquiv_symm_apply_fst (F₁ : FiniteFiltration K Z₁ m)
    (F₂ : FiniteFiltration K Z₂ m) (x : F₁.StepSlot ⊕ F₂.StepSlot) :
    ((stepSlotProdEquiv F₁ F₂).symm x).1 = Sum.elim Sigma.fst Sigma.fst x := by cases x <;> rfl

/-- Step preservation of `stepSlotProdEquiv F₁ F₂`. -/
@[simp, grind =] theorem stepSlotProdEquiv_apply_fst (F₁ : FiniteFiltration K Z₁ m)
    (F₂ : FiniteFiltration K Z₂ m) (s : (F₁.prod F₂).StepSlot) :
    Sum.elim Sigma.fst Sigma.fst (stepSlotProdEquiv F₁ F₂ s) = s.1 := by
  obtain ⟨x, rfl⟩ := (stepSlotProdEquiv F₁ F₂).symm.surjective s; simp

/-- Left-summand step preservation under `stepSlotProdEquiv`. -/
theorem fst_eq_of_stepSlotProdEquiv_eq_inl {F₁ : FiniteFiltration K Z₁ m}
    {F₂ : FiniteFiltration K Z₂ m} {s : (F₁.prod F₂).StepSlot} {s₁ : F₁.StepSlot}
    (h : stepSlotProdEquiv F₁ F₂ s = Sum.inl s₁) : s₁.1 = s.1 := by
  simpa [h] using stepSlotProdEquiv_apply_fst F₁ F₂ s

/-- Right-summand step preservation under `stepSlotProdEquiv`. -/
theorem fst_eq_of_stepSlotProdEquiv_eq_inr {F₁ : FiniteFiltration K Z₁ m}
    {F₂ : FiniteFiltration K Z₂ m} {s : (F₁.prod F₂).StepSlot} {s₂ : F₂.StepSlot}
    (h : stepSlotProdEquiv F₁ F₂ s = Sum.inr s₂) : s₂.1 = s.1 := by
  simpa [h] using stepSlotProdEquiv_apply_fst F₁ F₂ s

end ProdDivisionRing

/-! ### Canonical nonzero-vector entry step and opposite-filtration partner index -/

section EntryAndOppositeSemiring

private theorem exists_mem_succ_aux {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] :
    ∀ (m : ℕ) (g : Fin (m + 1) → Submodule R M) {γ : M},
      γ ∉ g 0 → γ ∈ g (Fin.last m) → ∃ i : Fin m, γ ∈ g i.succ ∧ γ ∉ g i.castSucc
  | 0, _, _, h0, hlast => False.elim (h0 hlast)
  | m + 1, g, γ, h0, hlast => by
    by_cases hmid : γ ∈ g (Fin.last m).castSucc
    · obtain ⟨i, hi₁, hi₂⟩ :=
        exists_mem_succ_aux m (fun k ↦ g k.castSucc) (by simpa using h0) hmid
      exact ⟨i.castSucc, by simpa using hi₁, by simpa using hi₂⟩
    · exact ⟨Fin.last m, by simpa using hlast, hmid⟩

private theorem exists_greatest_fin_aux :
    ∀ (l : ℕ) (P : Fin (l + 1) → Prop), P 0 →
      ∃ k : Fin (l + 1), P k ∧ ∀ q : Fin (l + 1), k < q → ¬ P q
  | 0, _, h0 => ⟨0, h0, fun q hq ↦ absurd (Fin.eq_zero q).symm hq.ne⟩
  | l + 1, P, h0 => by
    by_cases hlast : P (Fin.last (l + 1))
    · exact ⟨Fin.last (l + 1), hlast, fun q hq ↦ absurd hq (not_lt_of_ge (Fin.le_last q))⟩
    · obtain ⟨k, hk, hmax⟩ := exists_greatest_fin_aux l (fun s ↦ P s.castSucc) h0
      refine ⟨k.castSucc, hk, fun q hq ↦ ?_⟩
      rcases Fin.eq_castSucc_or_eq_last q with ⟨s, rfl⟩ | rfl
      · exact hmax s (Fin.castSucc_lt_castSucc_iff.mp hq)
      · exact hlast

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {m l : ℕ}

/-- Every nonzero element $\gamma \in M \setminus \{0\}$ enters $F$ at some step
$i \in \mathrm{Fin}\,m$ satisfying $\gamma \in F(i + 1) \setminus F(i)$. -/
theorem exists_mem_succ_notMem_castSucc (F : FiniteFiltration R M m) {γ : M} (hγ : γ ≠ 0) :
    ∃ i : Fin m, γ ∈ F i.succ ∧ γ ∉ F i.castSucc :=
  exists_mem_succ_aux m F (by simpa using hγ) (by simp)

/-- Every nonzero element $\gamma \in M \setminus \{0\}$ enters $F$ at a unique step
$i \in \mathrm{Fin}\,m$ satisfying $\gamma \in F(i + 1) \setminus F(i)$. -/
theorem existsUnique_mem_succ_notMem_castSucc (F : FiniteFiltration R M m) {γ : M} (hγ : γ ≠ 0) :
    ∃! i : Fin m, γ ∈ F i.succ ∧ γ ∉ F i.castSucc := by
  obtain ⟨i, hi⟩ := F.exists_mem_succ_notMem_castSucc hγ
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  rcases lt_trichotomy j i with hji | rfl | hij
  · exact False.elim (hi.2 (F.mono (Fin.succ_le_castSucc_iff.mpr hji) hj.1))
  · rfl
  · exact False.elim (hj.2 (F.mono (Fin.succ_le_castSucc_iff.mpr hij) hi.1))

/-- Canonical entry step $i^*(\gamma) \in \mathrm{Fin}\,m$ of nonzero $\gamma \in M$ in $F$. -/
noncomputable def entryStep (F : FiniteFiltration R M m) {γ : M} (hγ : γ ≠ 0) : Fin m :=
  Classical.choose (F.exists_mem_succ_notMem_castSucc hγ)

/-- Definitional unfolding of `entryStep`. -/
theorem entryStep_def (F : FiniteFiltration R M m) {γ : M} (hγ : γ ≠ 0) :
    F.entryStep hγ = Classical.choose (F.exists_mem_succ_notMem_castSucc hγ) := rfl

/-- A nonzero element $\gamma$ belongs to $F(i^*(\gamma) + 1)$. -/
@[simp] theorem mem_succ_entryStep (F : FiniteFiltration R M m) {γ : M} (hγ : γ ≠ 0) :
    γ ∈ F (F.entryStep hγ).succ := (Classical.choose_spec (F.exists_mem_succ_notMem_castSucc hγ)).1

/-- A nonzero element $\gamma$ does not belong to $F(i^*(\gamma))$. -/
@[simp] theorem notMem_castSucc_entryStep (F : FiniteFiltration R M m) {γ : M} (hγ : γ ≠ 0) :
    γ ∉ F (F.entryStep hγ).castSucc :=
  (Classical.choose_spec (F.exists_mem_succ_notMem_castSucc hγ)).2

/-- Order characterization of `Submodule.FiniteFiltration.entryStep`:
$i^*(\gamma) \le j \iff \gamma \in F(j + 1)$. -/
@[simp, grind =] theorem entryStep_le_iff (F : FiniteFiltration R M m) {γ : M} (hγ : γ ≠ 0)
    (j : Fin m) : F.entryStep hγ ≤ j ↔ γ ∈ F j.succ := by
  refine ⟨fun hle ↦ F.mono (Fin.succ_le_succ_iff.mpr hle) (F.mem_succ_entryStep hγ), fun hj ↦ ?_⟩
  by_contra! hlt
  exact F.notMem_castSucc_entryStep hγ (F.mono (Fin.succ_le_castSucc_iff.mpr hlt) hj)

/-- Strict-inequality characterization of `Submodule.FiniteFiltration.entryStep`. -/
theorem lt_entryStep_iff (F : FiniteFiltration R M m) {γ : M} (hγ : γ ≠ 0) (j : Fin m) :
    j < F.entryStep hγ ↔ γ ∉ F j.succ := by rw [← not_le, F.entryStep_le_iff hγ]

/-- Uniqueness of `entryStep` from $\gamma \in F(i + 1) \setminus F(i)$. -/
theorem eq_entryStep_of_mem_succ_notMem_castSucc (F : FiniteFiltration R M m) {γ : M}
    (hγ : γ ≠ 0) {i : Fin m} (hsucc : γ ∈ F i.succ) (hcast : γ ∉ F i.castSucc) :
    i = F.entryStep hγ :=
  (F.existsUnique_mem_succ_notMem_castSucc hγ).unique ⟨hsucc, hcast⟩
    ⟨F.mem_succ_entryStep hγ, F.notMem_castSucc_entryStep hγ⟩

/-- Exact characterization of `Submodule.FiniteFiltration.entryStep` by
$\gamma \in F(i + 1) \setminus F(i)$. -/
theorem entryStep_eq_iff (F : FiniteFiltration R M m) {γ : M} (hγ : γ ≠ 0) (i : Fin m) :
    F.entryStep hγ = i ↔ γ ∈ F i.succ ∧ γ ∉ F i.castSucc :=
  ⟨fun h ↦ h ▸ ⟨F.mem_succ_entryStep hγ, F.notMem_castSucc_entryStep hγ⟩,
   fun ⟨hsucc, hcast⟩ ↦ (F.eq_entryStep_of_mem_succ_notMem_castSucc hγ hsucc hcast).symm⟩

/-- Compatibility of `Submodule.FiniteFiltration.entryStep` with submodule restriction $F|_W$. -/
@[simp, grind =] theorem entryStep_restrict (F : FiniteFiltration R M m) (W : Submodule R M)
    {γ : W} (hγ : γ ≠ 0) :
    (F.restrict W).entryStep hγ = F.entryStep (mt Submodule.coe_eq_zero.mp hγ) := by
  rw [entryStep_eq_iff]; exact ⟨F.mem_succ_entryStep _, F.notMem_castSucc_entryStep _⟩

/-- Given $D : \mathrm{Fin}(l + 1) \to \mathrm{Submodule}\,R\,M$ with $D(0) = \top$ and
$s = (i, r) \in F.\mathrm{StepSlot}$, there is a greatest $k$ with $r < \mu_{F|_{D(k)}}(i)$. -/
theorem exists_lt_stepMultiplicity_restrict (F : FiniteFiltration R M m)
    (D : Fin (l + 1) → Submodule R M) (hD0 : D 0 = ⊤) (s : F.StepSlot) :
    ∃ k : Fin (l + 1), (s.2 : ℕ) < (F.restrict (D k)).stepMultiplicity s.1 ∧
      ∀ q : Fin (l + 1), k < q → ¬ ((s.2 : ℕ) < (F.restrict (D q)).stepMultiplicity s.1) := by
  refine exists_greatest_fin_aux l
    (fun k ↦ (s.2 : ℕ) < (F.restrict (D k)).stepMultiplicity s.1) ?_
  rw [hD0, F.stepMultiplicity_restrict_top]; exact s.2.isLt

/-- Greatest downward-filtration index $k^*(s) \in \mathrm{Fin}(l + 1)$ at which
$\mu_{F|_{D(k)}}(s_1)$ exceeds the slot offset $s_2$ of $s$. -/
noncomputable def oppositePartnerIndex (F : FiniteFiltration R M m)
    (D : Fin (l + 1) → Submodule R M) (hD0 : D 0 = ⊤) (s : F.StepSlot) : Fin (l + 1) :=
  Classical.choose (F.exists_lt_stepMultiplicity_restrict D hD0 s)

/-- Definitional unfolding of `oppositePartnerIndex`. -/
theorem oppositePartnerIndex_def (F : FiniteFiltration R M m)
    (D : Fin (l + 1) → Submodule R M) (hD0 : D 0 = ⊤) (s : F.StepSlot) :
    F.oppositePartnerIndex D hD0 s =
      Classical.choose (F.exists_lt_stepMultiplicity_restrict D hD0 s) := rfl

/-- `oppositePartnerIndex` witnesses `s.2 < (F.restrict (D k*)).stepMultiplicity s.1`. -/
theorem lt_stepMultiplicity_restrict_oppositePartnerIndex (F : FiniteFiltration R M m)
    (D : Fin (l + 1) → Submodule R M) (hD0 : D 0 = ⊤) (s : F.StepSlot) :
    (s.2 : ℕ) < (F.restrict (D (F.oppositePartnerIndex D hD0 s))).stepMultiplicity s.1 :=
  (Classical.choose_spec (F.exists_lt_stepMultiplicity_restrict D hD0 s)).1

/-- Maximality of `oppositePartnerIndex`: no `q > k*(s)` satisfies `s.2 < μ_{F|_{D(q)}}(s.1)`. -/
theorem not_lt_stepMultiplicity_restrict_of_oppositePartnerIndex_lt (F : FiniteFiltration R M m)
    (D : Fin (l + 1) → Submodule R M) (hD0 : D 0 = ⊤) (s : F.StepSlot) {q : Fin (l + 1)}
    (hq : F.oppositePartnerIndex D hD0 s < q) :
    ¬ ((s.2 : ℕ) < (F.restrict (D q)).stepMultiplicity s.1) :=
  (Classical.choose_spec (F.exists_lt_stepMultiplicity_restrict D hD0 s)).2 q hq

end EntryAndOppositeSemiring

/-- When $\gamma + W \in M \mathbin{/} W$ is nonzero, its entry step in $F / W$ is at most the
ambient entry step of $\gamma$ in $F$. -/
theorem entryStep_quotient_le {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {m : ℕ}
    (F : FiniteFiltration R M m) (W : Submodule R M) {γ : M} (hγ : γ ≠ 0) (hq : W.mkQ γ ≠ 0) :
    (F.quotient W).entryStep hq ≤ F.entryStep hγ := by
  rw [entryStep_le_iff, quotient_apply]; exact Submodule.mem_map_of_mem (F.mem_succ_entryStep hγ)

section EntryAndOppositeDivisionRing

variable {K Z : Type*} [DivisionRing K] [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]
  {m l : ℕ}

/-- At the canonical entry step $i^*(\gamma)$ of any $\gamma \in Z \setminus \{0\}$ in a
finite-dimensional vector space $Z$ over a division ring $K$, $1 \le \mu_F(i^*(\gamma))$. -/
theorem stepMultiplicity_entryStep_pos (F : FiniteFiltration K Z m) {γ : Z} (hγ : γ ≠ 0) :
    1 ≤ F.stepMultiplicity (F.entryStep hγ) := by
  have hle : F (F.entryStep hγ).castSucc ⊔ Submodule.span K {γ} ≤ F (F.entryStep hγ).succ :=
    sup_le (F.mono (Fin.castSucc_le_succ _))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (F.mem_succ_entryStep hγ))
  have hmono := Submodule.finrank_mono hle
  rw [Submodule.finrank_sup_span_singleton (F.notMem_castSucc_entryStep hγ)] at hmono
  rw [stepMultiplicity_def]; omega

/-- Every $\gamma \in Z \setminus \{0\}$ in a finite-dimensional vector space $Z$ over a division
ring $K$ witnesses a slot in `F.StepSlot` at its canonical entry step. -/
theorem exists_stepSlot_eq_entryStep (F : FiniteFiltration K Z m) {γ : Z} (hγ : γ ≠ 0) :
    ∃ s : F.StepSlot, s.1 = F.entryStep hγ :=
  ⟨⟨F.entryStep hγ, ⟨0, F.stepMultiplicity_entryStep_pos hγ⟩⟩, rfl⟩

/-- Order characterization of `Submodule.FiniteFiltration.oppositePartnerIndex` on a
finite-dimensional vector space $Z$ over a division ring $K$ for an antitone family $D$ with
$D(0) = \top$: $r < \mu_{F|_{D(q)}}(i) \iff q \le k^*(s)$. -/
@[simp] theorem lt_stepMultiplicity_restrict_iff (F : FiniteFiltration K Z m)
    (D : Fin (l + 1) → Submodule K Z) (hD0 : D 0 = ⊤) (hD : Antitone D)
    (s : F.StepSlot) (q : Fin (l + 1)) :
    (s.2 : ℕ) < (F.restrict (D q)).stepMultiplicity s.1 ↔
      q ≤ F.oppositePartnerIndex D hD0 s := by
  refine ⟨fun hlt ↦ ?_, fun hle ↦
    (F.lt_stepMultiplicity_restrict_oppositePartnerIndex D hD0 s).trans_le
      (F.stepMultiplicity_restrict_mono (hD hle) s.1)⟩
  by_contra! hgt
  exact F.not_lt_stepMultiplicity_restrict_of_oppositePartnerIndex_lt D hD0 s hgt hlt

end EntryAndOppositeDivisionRing

end FiniteFiltration

/-! ### Birth-indexed elder-rule pairings -/

/-- A birth-indexed elder-rule pairing of length $m$ on an $R$-module $M$, bundling a finite
exhaustive submodule filtration $F$, monotone step thresholds $t : \mathrm{Fin}\,m \to_{\mathrm{o}}
\mathbb{R}$, and partner death thresholds $\pi : F.\mathrm{StepSlot} \to \mathbb{R}$ with
$t(s_1) \le \pi(s)$. -/
@[ext]
structure BirthElderPairing (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] (m : ℕ) where
  /-- Underlying finite exhaustive submodule filtration of $M$. -/
  filtration : FiniteFiltration R M m
  /-- Monotone step-threshold map $t : \mathrm{Fin}\,m \to_{\mathrm{o}} \mathbb{R}$. -/
  stepThreshold : Fin m →o ℝ
  /-- Partner death-threshold map $\pi : \mathrm{filtration.StepSlot} \to \mathbb{R}$. -/
  partnerThreshold : filtration.StepSlot → ℝ
  /-- Every slot's birth threshold is bounded above by its paired death threshold. -/
  stepThreshold_le_partner : ∀ s, stepThreshold s.1 ≤ partnerThreshold s

namespace BirthElderPairing

section Semiring

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {m : ℕ}

/-- Planar birth-death point family $s \mapsto (t(s_1), \pi(s))$ in $\mathbb{R}^2$. -/
def pointFamily (P : BirthElderPairing R M m) (s : P.filtration.StepSlot) : ℝ × ℝ :=
  (P.stepThreshold s.1, P.partnerThreshold s)

/-- Definitional unfolding of `BirthElderPairing.pointFamily`. -/
theorem pointFamily_def (P : BirthElderPairing R M m) :
    P.pointFamily = fun s ↦ (P.stepThreshold s.1, P.partnerThreshold s) := rfl

/-- Evaluation of `BirthElderPairing.pointFamily` at slot `s`. -/
@[simp, grind =] theorem pointFamily_apply (P : BirthElderPairing R M m)
    (s : P.filtration.StepSlot) : P.pointFamily s = (P.stepThreshold s.1, P.partnerThreshold s) :=
  rfl

/-- Every planar point emitted by a `Submodule.BirthElderPairing` satisfies $b \le d$. -/
theorem pointFamily_fst_le_snd (P : BirthElderPairing R M m) (s : P.filtration.StepSlot) :
    (P.pointFamily s).1 ≤ (P.pointFamily s).2 := P.stepThreshold_le_partner s

end Semiring

/-- Cycle realization for a `Submodule.BirthElderPairing` on a finite-dimensional vector space $Z$
over a division ring $K$: if $\gamma \neq 0$ enters at $i^* = i^*(\gamma)$ and all slots at $i^*$
have death threshold at most $d$, some slot at $i^*$ satisfies $t(i^*) = b' \le d' \le d$. -/
theorem exists_slot_at_entryStep {K Z : Type*} [DivisionRing K] [AddCommGroup Z] [Module K Z]
    [FiniteDimensional K Z] {m : ℕ} (P : BirthElderPairing K Z m) {γ : Z} (hγ : γ ≠ 0) {d : ℝ}
    (hdeath : ∀ r : Fin (P.filtration.stepMultiplicity (P.filtration.entryStep hγ)),
      P.partnerThreshold ⟨P.filtration.entryStep hγ, r⟩ ≤ d) :
    ∃ s : P.filtration.StepSlot,
      s.1 = P.filtration.entryStep hγ ∧
      (P.pointFamily s).1 = P.stepThreshold (P.filtration.entryStep hγ) ∧
      (P.pointFamily s).1 ≤ (P.pointFamily s).2 ∧ (P.pointFamily s).2 ≤ d := by
  let r₀ : Fin (P.filtration.stepMultiplicity (P.filtration.entryStep hγ)) :=
    ⟨0, P.filtration.stepMultiplicity_entryStep_pos hγ⟩
  exact ⟨⟨P.filtration.entryStep hγ, r₀⟩, rfl, rfl,
    P.stepThreshold_le_partner ⟨P.filtration.entryStep hγ, r₀⟩, hdeath r₀⟩

section DirectSum

variable {K Z₁ Z₂ : Type*} [DivisionRing K]
  [AddCommGroup Z₁] [Module K Z₁] [FiniteDimensional K Z₁]
  [AddCommGroup Z₂] [Module K Z₂] [FiniteDimensional K Z₂] {m : ℕ}

/-- Direct sum of two `Submodule.BirthElderPairing` structures sharing `P₁.stepThreshold =
P₂.stepThreshold` on finite-dimensional vector spaces $Z_1, Z_2$ over a division ring $K$. -/
noncomputable def directSum (P₁ : BirthElderPairing K Z₁ m) (P₂ : BirthElderPairing K Z₂ m)
    (h : P₁.stepThreshold = P₂.stepThreshold) : BirthElderPairing K (Z₁ × Z₂) m where
  filtration := P₁.filtration.prod P₂.filtration
  stepThreshold := P₁.stepThreshold
  partnerThreshold s :=
    Sum.elim P₁.partnerThreshold P₂.partnerThreshold
      (FiniteFiltration.stepSlotProdEquiv P₁.filtration P₂.filtration s)
  stepThreshold_le_partner s := by
    rcases heq : FiniteFiltration.stepSlotProdEquiv P₁.filtration P₂.filtration s with s₁ | s₂
    · rw [Sum.elim_inl, ← FiniteFiltration.fst_eq_of_stepSlotProdEquiv_eq_inl heq]
      exact P₁.stepThreshold_le_partner s₁
    · rw [Sum.elim_inr, h, ← FiniteFiltration.fst_eq_of_stepSlotProdEquiv_eq_inr heq]
      exact P₂.stepThreshold_le_partner s₂

/-- Definitional unfolding of `BirthElderPairing.directSum`. -/
theorem directSum_def (P₁ : BirthElderPairing K Z₁ m) (P₂ : BirthElderPairing K Z₂ m)
    (h : P₁.stepThreshold = P₂.stepThreshold) :
    P₁.directSum P₂ h = ⟨P₁.filtration.prod P₂.filtration, P₁.stepThreshold,
      fun s ↦ Sum.elim P₁.partnerThreshold P₂.partnerThreshold
        (FiniteFiltration.stepSlotProdEquiv P₁.filtration P₂.filtration s),
      (P₁.directSum P₂ h).stepThreshold_le_partner⟩ := rfl

/-- Underlying filtration of `P₁.directSum P₂ h` is `P₁.filtration.prod P₂.filtration`. -/
@[simp, grind =] theorem directSum_filtration (P₁ : BirthElderPairing K Z₁ m)
    (P₂ : BirthElderPairing K Z₂ m) (h : P₁.stepThreshold = P₂.stepThreshold) :
    (P₁.directSum P₂ h).filtration = P₁.filtration.prod P₂.filtration := rfl

/-- Step thresholds of `P₁.directSum P₂ h` equal `P₁.stepThreshold`. -/
@[simp, grind =] theorem directSum_stepThreshold (P₁ : BirthElderPairing K Z₁ m)
    (P₂ : BirthElderPairing K Z₂ m) (h : P₁.stepThreshold = P₂.stepThreshold) :
    (P₁.directSum P₂ h).stepThreshold = P₁.stepThreshold := rfl

/-- Partner threshold of `P₁.directSum P₂ h` evaluated via `stepSlotProdEquiv`. -/
@[simp, grind =] theorem directSum_partnerThreshold (P₁ : BirthElderPairing K Z₁ m)
    (P₂ : BirthElderPairing K Z₂ m) (h : P₁.stepThreshold = P₂.stepThreshold)
    (s : (P₁.filtration.prod P₂.filtration).StepSlot) :
    (P₁.directSum P₂ h).partnerThreshold s =
      Sum.elim P₁.partnerThreshold P₂.partnerThreshold
        (FiniteFiltration.stepSlotProdEquiv P₁.filtration P₂.filtration s) := rfl

/-- Reindexing `(P₁.directSum P₂ h).pointFamily` along `(stepSlotProdEquiv _ _).symm` recovers
`Sum.elim P₁.pointFamily P₂.pointFamily`. -/
theorem pointFamily_directSum_symm (P₁ : BirthElderPairing K Z₁ m) (P₂ : BirthElderPairing K Z₂ m)
    (h : P₁.stepThreshold = P₂.stepThreshold)
    (x : P₁.filtration.StepSlot ⊕ P₂.filtration.StepSlot) :
    (P₁.directSum P₂ h).pointFamily
        ((FiniteFiltration.stepSlotProdEquiv P₁.filtration P₂.filtration).symm x) =
      Sum.elim P₁.pointFamily P₂.pointFamily x := by
  change (P₁.stepThreshold
      ((FiniteFiltration.stepSlotProdEquiv P₁.filtration P₂.filtration).symm x).1,
    Sum.elim P₁.partnerThreshold P₂.partnerThreshold
      (FiniteFiltration.stepSlotProdEquiv P₁.filtration P₂.filtration
        ((FiniteFiltration.stepSlotProdEquiv P₁.filtration P₂.filtration).symm x))) =
    Sum.elim P₁.pointFamily P₂.pointFamily x
  rw [Equiv.apply_symm_apply, FiniteFiltration.stepSlotProdEquiv_symm_apply_fst]
  rcases x with s₁ | s₂
  · rfl
  · simp only [Sum.elim_inr, pointFamily_apply, h]

/-- Forward evaluation of `(P₁.directSum P₂ h).pointFamily` via `stepSlotProdEquiv`. -/
theorem pointFamily_directSum (P₁ : BirthElderPairing K Z₁ m) (P₂ : BirthElderPairing K Z₂ m)
    (h : P₁.stepThreshold = P₂.stepThreshold)
    (s : (P₁.filtration.prod P₂.filtration).StepSlot) :
    (P₁.directSum P₂ h).pointFamily s =
      Sum.elim P₁.pointFamily P₂.pointFamily
        (FiniteFiltration.stepSlotProdEquiv P₁.filtration P₂.filtration s) := by
  have key := P₁.pointFamily_directSum_symm P₂ h
    (FiniteFiltration.stepSlotProdEquiv P₁.filtration P₂.filtration s)
  rwa [Equiv.symm_apply_apply] at key

end DirectSum

end BirthElderPairing

/-! ### Death-indexed elder-rule pairings and opposite-filtration construction -/

/-- A death-indexed elder-rule pairing of length $m$ on an $R$-module $M$, bundling a finite
exhaustive submodule filtration $F$, monotone step thresholds $t : \mathrm{Fin}\,m \to_{\mathrm{o}}
\mathbb{R}$, and partner birth thresholds $\pi : F.\mathrm{StepSlot} \to \mathbb{R}$ with
$\pi(s) \le t(s_1)$. -/
@[ext]
structure DeathElderPairing (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] (m : ℕ) where
  /-- Underlying finite exhaustive submodule filtration of $M$. -/
  filtration : FiniteFiltration R M m
  /-- Monotone step-threshold map $t : \mathrm{Fin}\,m \to_{\mathrm{o}} \mathbb{R}$. -/
  stepThreshold : Fin m →o ℝ
  /-- Partner birth-threshold map $\pi : \mathrm{filtration.StepSlot} \to \mathbb{R}$. -/
  partnerThreshold : filtration.StepSlot → ℝ
  /-- Every slot's partner birth threshold is bounded above by its death step threshold. -/
  partner_le_stepThreshold : ∀ s, partnerThreshold s ≤ stepThreshold s.1

namespace DeathElderPairing

section Semiring

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {m l : ℕ}

/-- Planar birth-death point family $s \mapsto (\pi(s), t(s_1))$ in $\mathbb{R}^2$. -/
def pointFamily (P : DeathElderPairing R M m) (s : P.filtration.StepSlot) : ℝ × ℝ :=
  (P.partnerThreshold s, P.stepThreshold s.1)

/-- Definitional unfolding of `DeathElderPairing.pointFamily`. -/
theorem pointFamily_def (P : DeathElderPairing R M m) :
    P.pointFamily = fun s ↦ (P.partnerThreshold s, P.stepThreshold s.1) := rfl

/-- Evaluation of `DeathElderPairing.pointFamily` at slot `s`. -/
@[simp, grind =] theorem pointFamily_apply (P : DeathElderPairing R M m)
    (s : P.filtration.StepSlot) : P.pointFamily s = (P.partnerThreshold s, P.stepThreshold s.1) :=
  rfl

/-- Every planar point emitted by a `Submodule.DeathElderPairing` satisfies $b \le d$. -/
theorem pointFamily_fst_le_snd (P : DeathElderPairing R M m) (s : P.filtration.StepSlot) :
    (P.pointFamily s).1 ≤ (P.pointFamily s).2 := P.partner_le_stepThreshold s

/-- Basis-free death-indexed elder-rule pairing constructed from an upward filtration $F$ (with
monotone step thresholds $t$) and a downward family $D : \mathrm{Fin}(l + 1) \to
\mathrm{Submodule}\,R\,M$ with $D(0) = \top$ and thresholds $p : \mathrm{Fin}(l + 1) \to
\mathbb{R}$ satisfying $p(q) \le t(i)$ whenever $0 < \mu_{F|_{D(q)}}(i)$. -/
noncomputable def ofOppositeFiltration (F : FiniteFiltration R M m) (t : Fin m →o ℝ)
    (D : Fin (l + 1) → Submodule R M) (hD0 : D 0 = ⊤) (p : Fin (l + 1) → ℝ)
    (hp_le : ∀ (i : Fin m) (q : Fin (l + 1)),
      0 < (F.restrict (D q)).stepMultiplicity i → p q ≤ t i) :
    DeathElderPairing R M m where
  filtration := F
  stepThreshold := t
  partnerThreshold s := p (F.oppositePartnerIndex D hD0 s)
  partner_le_stepThreshold s :=
    hp_le s.1 (F.oppositePartnerIndex D hD0 s)
      ((Nat.zero_le _).trans_lt (F.lt_stepMultiplicity_restrict_oppositePartnerIndex D hD0 s))

/-- Definitional unfolding of `DeathElderPairing.ofOppositeFiltration`. -/
theorem ofOppositeFiltration_def (F : FiniteFiltration R M m) (t : Fin m →o ℝ)
    (D : Fin (l + 1) → Submodule R M) (hD0 : D 0 = ⊤) (p : Fin (l + 1) → ℝ)
    (hp_le : ∀ (i : Fin m) (q : Fin (l + 1)),
      0 < (F.restrict (D q)).stepMultiplicity i → p q ≤ t i) :
    ofOppositeFiltration F t D hD0 p hp_le = ⟨F, t, fun s ↦ p (F.oppositePartnerIndex D hD0 s),
      (ofOppositeFiltration F t D hD0 p hp_le).partner_le_stepThreshold⟩ := rfl

/-- Underlying filtration of `ofOppositeFiltration` is `F`. -/
@[simp, grind =] theorem ofOppositeFiltration_filtration (F : FiniteFiltration R M m)
    (t : Fin m →o ℝ) (D : Fin (l + 1) → Submodule R M) (hD0 : D 0 = ⊤) (p : Fin (l + 1) → ℝ)
    (hp_le : ∀ (i : Fin m) (q : Fin (l + 1)),
      0 < (F.restrict (D q)).stepMultiplicity i → p q ≤ t i) :
    (ofOppositeFiltration F t D hD0 p hp_le).filtration = F := rfl

/-- Step thresholds of `ofOppositeFiltration` equal `t`. -/
@[simp, grind =] theorem ofOppositeFiltration_stepThreshold (F : FiniteFiltration R M m)
    (t : Fin m →o ℝ) (D : Fin (l + 1) → Submodule R M) (hD0 : D 0 = ⊤) (p : Fin (l + 1) → ℝ)
    (hp_le : ∀ (i : Fin m) (q : Fin (l + 1)),
      0 < (F.restrict (D q)).stepMultiplicity i → p q ≤ t i) :
    (ofOppositeFiltration F t D hD0 p hp_le).stepThreshold = t := rfl

/-- Partner threshold of `ofOppositeFiltration` at slot `s` is `p (F.oppositePartnerIndex D hD0 s)`.
-/
@[simp, grind =] theorem ofOppositeFiltration_partnerThreshold (F : FiniteFiltration R M m)
    (t : Fin m →o ℝ) (D : Fin (l + 1) → Submodule R M) (hD0 : D 0 = ⊤) (p : Fin (l + 1) → ℝ)
    (hp_le : ∀ (i : Fin m) (q : Fin (l + 1)),
      0 < (F.restrict (D q)).stepMultiplicity i → p q ≤ t i) (s : F.StepSlot) :
    (ofOppositeFiltration F t D hD0 p hp_le).partnerThreshold s =
      p (F.oppositePartnerIndex D hD0 s) := rfl

/-- Every partner threshold of `Submodule.DeathElderPairing.ofOppositeFiltration` at $s = (i, r)$
equals $p(k)$ for some $k \in \mathrm{Fin}(l + 1)$ with $r < \mu_{F|_{D(k)}}(i)$. -/
theorem exists_partnerThreshold_ofOppositeFiltration_eq (F : FiniteFiltration R M m)
    (t : Fin m →o ℝ) (D : Fin (l + 1) → Submodule R M) (hD0 : D 0 = ⊤) (p : Fin (l + 1) → ℝ)
    (hp_le : ∀ (i : Fin m) (q : Fin (l + 1)),
      0 < (F.restrict (D q)).stepMultiplicity i → p q ≤ t i) (s : F.StepSlot) :
    ∃ k : Fin (l + 1),
      (ofOppositeFiltration F t D hD0 p hp_le).partnerThreshold s = p k ∧
      (s.2 : ℕ) < (F.restrict (D k)).stepMultiplicity s.1 :=
  ⟨F.oppositePartnerIndex D hD0 s, rfl,
    F.lt_stepMultiplicity_restrict_oppositePartnerIndex D hD0 s⟩

end Semiring

section DivisionRing

variable {K Z : Type*} [DivisionRing K] [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]
  {m l : ℕ}

/-- Cycle realization for a `Submodule.DeathElderPairing` on a finite-dimensional vector space $Z$
over a division ring $K$: if $\gamma \neq 0$ enters at $i^* = i^*(\gamma)$ and every slot at $i^*$
has partner birth threshold at least $b$, some slot $s$ at $i^*$ satisfies
$b \le b' \le d' = t(i^*)$. -/
theorem exists_slot_at_entryStep (P : DeathElderPairing K Z m) {γ : Z} (hγ : γ ≠ 0) {b : ℝ}
    (hbirth : ∀ r : Fin (P.filtration.stepMultiplicity (P.filtration.entryStep hγ)),
      b ≤ P.partnerThreshold ⟨P.filtration.entryStep hγ, r⟩) :
    ∃ s : P.filtration.StepSlot,
      s.1 = P.filtration.entryStep hγ ∧ b ≤ (P.pointFamily s).1 ∧
      (P.pointFamily s).1 ≤ (P.pointFamily s).2 ∧
      (P.pointFamily s).2 = P.stepThreshold (P.filtration.entryStep hγ) := by
  let r₀ : Fin (P.filtration.stepMultiplicity (P.filtration.entryStep hγ)) :=
    ⟨0, P.filtration.stepMultiplicity_entryStep_pos hγ⟩
  exact ⟨⟨P.filtration.entryStep hγ, r₀⟩, rfl, hbirth r₀,
    P.partner_le_stepThreshold ⟨P.filtration.entryStep hγ, r₀⟩, rfl⟩

/-- Opposite-filtration cycle birth-death bound on a finite-dimensional vector space $Z$ over a
division ring $K$: if $D$ is antitone with $D(0) = \top$, $p$ is monotone with $p(q) \le t(i)$
whenever $0 < \mu_{F|_{D(q)}}(i)$, and $\gamma \in D(k) \setminus \{0\}$ enters $F$ at
$i^* = i^*(\gamma)$, then some slot $s$ at $i^*$ has point $(b', d')$ in `ofOppositeFiltration`
satisfying $p(k) \le b' \le d' = t(i^*)$. -/
theorem exists_slot_ofOppositeFiltration_at_entryStep
    (F : FiniteFiltration K Z m) (t : Fin m →o ℝ)
    (D : Fin (l + 1) → Submodule K Z) (hD0 : D 0 = ⊤) (hD : Antitone D)
    (p : Fin (l + 1) → ℝ) (hp_mono : Monotone p)
    (hp_le : ∀ (i : Fin m) (q : Fin (l + 1)),
      0 < (F.restrict (D q)).stepMultiplicity i → p q ≤ t i)
    {γ : Z} (hγ : γ ≠ 0) {k : Fin (l + 1)} (hγD : γ ∈ D k) :
    ∃ s : F.StepSlot,
      s.1 = F.entryStep hγ ∧
      p k ≤ ((ofOppositeFiltration F t D hD0 p hp_le).pointFamily s).1 ∧
      ((ofOppositeFiltration F t D hD0 p hp_le).pointFamily s).1 ≤
        ((ofOppositeFiltration F t D hD0 p hp_le).pointFamily s).2 ∧
      ((ofOppositeFiltration F t D hD0 p hp_le).pointFamily s).2 = t (F.entryStep hγ) := by
  let iStar : Fin m := F.entryStep hγ
  let γW : D k := ⟨γ, hγD⟩
  have hγW : γW ≠ 0 := fun h ↦ hγ (congrArg Subtype.val h)
  have hposW : 0 < (F.restrict (D k)).stepMultiplicity iStar := by
    have hentry : (F.restrict (D k)).entryStep hγW = iStar := F.entryStep_restrict (D k) hγW
    simpa only [hentry] using Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp
      ((F.restrict (D k)).stepMultiplicity_entryStep_pos hγW))
  let s₀ : F.StepSlot := ⟨iStar, ⟨0, F.stepMultiplicity_entryStep_pos hγ⟩⟩
  have hk_le : k ≤ F.oppositePartnerIndex D hD0 s₀ :=
    (F.lt_stepMultiplicity_restrict_iff D hD0 hD s₀ k).mp hposW
  let P := ofOppositeFiltration F t D hD0 p hp_le
  exact ⟨s₀, rfl, hp_mono hk_le, P.pointFamily_fst_le_snd s₀, rfl⟩

end DivisionRing

section DirectSum

variable {K Z₁ Z₂ : Type*} [DivisionRing K]
  [AddCommGroup Z₁] [Module K Z₁] [FiniteDimensional K Z₁]
  [AddCommGroup Z₂] [Module K Z₂] [FiniteDimensional K Z₂] {m : ℕ}

/-- Direct sum of two `Submodule.DeathElderPairing` structures sharing `P₁.stepThreshold =
P₂.stepThreshold` on finite-dimensional vector spaces $Z_1, Z_2$ over a division ring $K$. -/
noncomputable def directSum (P₁ : DeathElderPairing K Z₁ m) (P₂ : DeathElderPairing K Z₂ m)
    (h : P₁.stepThreshold = P₂.stepThreshold) : DeathElderPairing K (Z₁ × Z₂) m where
  filtration := P₁.filtration.prod P₂.filtration
  stepThreshold := P₁.stepThreshold
  partnerThreshold s :=
    Sum.elim P₁.partnerThreshold P₂.partnerThreshold
      (FiniteFiltration.stepSlotProdEquiv P₁.filtration P₂.filtration s)
  partner_le_stepThreshold s := by
    rcases heq : FiniteFiltration.stepSlotProdEquiv P₁.filtration P₂.filtration s with s₁ | s₂
    · rw [Sum.elim_inl, ← FiniteFiltration.fst_eq_of_stepSlotProdEquiv_eq_inl heq]
      exact P₁.partner_le_stepThreshold s₁
    · rw [Sum.elim_inr, h, ← FiniteFiltration.fst_eq_of_stepSlotProdEquiv_eq_inr heq]
      exact P₂.partner_le_stepThreshold s₂

/-- Definitional unfolding of `DeathElderPairing.directSum`. -/
theorem directSum_def (P₁ : DeathElderPairing K Z₁ m) (P₂ : DeathElderPairing K Z₂ m)
    (h : P₁.stepThreshold = P₂.stepThreshold) :
    P₁.directSum P₂ h = ⟨P₁.filtration.prod P₂.filtration, P₁.stepThreshold,
      fun s ↦ Sum.elim P₁.partnerThreshold P₂.partnerThreshold
        (FiniteFiltration.stepSlotProdEquiv P₁.filtration P₂.filtration s),
      (P₁.directSum P₂ h).partner_le_stepThreshold⟩ := rfl

/-- Underlying filtration of `P₁.directSum P₂ h` is `P₁.filtration.prod P₂.filtration`. -/
@[simp, grind =] theorem directSum_filtration (P₁ : DeathElderPairing K Z₁ m)
    (P₂ : DeathElderPairing K Z₂ m) (h : P₁.stepThreshold = P₂.stepThreshold) :
    (P₁.directSum P₂ h).filtration = P₁.filtration.prod P₂.filtration := rfl

/-- Step thresholds of `P₁.directSum P₂ h` equal `P₁.stepThreshold`. -/
@[simp, grind =] theorem directSum_stepThreshold (P₁ : DeathElderPairing K Z₁ m)
    (P₂ : DeathElderPairing K Z₂ m) (h : P₁.stepThreshold = P₂.stepThreshold) :
    (P₁.directSum P₂ h).stepThreshold = P₁.stepThreshold := rfl

/-- Partner threshold of `P₁.directSum P₂ h` evaluated via `stepSlotProdEquiv`. -/
@[simp, grind =] theorem directSum_partnerThreshold (P₁ : DeathElderPairing K Z₁ m)
    (P₂ : DeathElderPairing K Z₂ m) (h : P₁.stepThreshold = P₂.stepThreshold)
    (s : (P₁.filtration.prod P₂.filtration).StepSlot) :
    (P₁.directSum P₂ h).partnerThreshold s =
      Sum.elim P₁.partnerThreshold P₂.partnerThreshold
        (FiniteFiltration.stepSlotProdEquiv P₁.filtration P₂.filtration s) := rfl

/-- Reindexing `(P₁.directSum P₂ h).pointFamily` along `(stepSlotProdEquiv _ _).symm` recovers
`Sum.elim P₁.pointFamily P₂.pointFamily`. -/
theorem pointFamily_directSum_symm (P₁ : DeathElderPairing K Z₁ m) (P₂ : DeathElderPairing K Z₂ m)
    (h : P₁.stepThreshold = P₂.stepThreshold)
    (x : P₁.filtration.StepSlot ⊕ P₂.filtration.StepSlot) :
    (P₁.directSum P₂ h).pointFamily
        ((FiniteFiltration.stepSlotProdEquiv P₁.filtration P₂.filtration).symm x) =
      Sum.elim P₁.pointFamily P₂.pointFamily x := by
  change (Sum.elim P₁.partnerThreshold P₂.partnerThreshold
      (FiniteFiltration.stepSlotProdEquiv P₁.filtration P₂.filtration
        ((FiniteFiltration.stepSlotProdEquiv P₁.filtration P₂.filtration).symm x)),
    P₁.stepThreshold
      ((FiniteFiltration.stepSlotProdEquiv P₁.filtration P₂.filtration).symm x).1) =
    Sum.elim P₁.pointFamily P₂.pointFamily x
  rw [Equiv.apply_symm_apply, FiniteFiltration.stepSlotProdEquiv_symm_apply_fst]
  rcases x with s₁ | s₂
  · rfl
  · simp only [Sum.elim_inr, pointFamily_apply, h]

/-- Forward evaluation of `(P₁.directSum P₂ h).pointFamily` via `stepSlotProdEquiv`. -/
theorem pointFamily_directSum (P₁ : DeathElderPairing K Z₁ m) (P₂ : DeathElderPairing K Z₂ m)
    (h : P₁.stepThreshold = P₂.stepThreshold)
    (s : (P₁.filtration.prod P₂.filtration).StepSlot) :
    (P₁.directSum P₂ h).pointFamily s =
      Sum.elim P₁.pointFamily P₂.pointFamily
        (FiniteFiltration.stepSlotProdEquiv P₁.filtration P₂.filtration s) := by
  have key := P₁.pointFamily_directSum_symm P₂ h
    (FiniteFiltration.stepSlotProdEquiv P₁.filtration P₂.filtration s)
  rwa [Equiv.symm_apply_apply] at key

end DirectSum

end DeathElderPairing

/-! ### Concrete two-dimensional rational plane witness -/

section RatPlaneWitness

/-- Complete two-step coordinate filtration $\bot \le \{v \mid v(1) = 0\} \le \top$ on
$\mathrm{Fin}\,2 \to \mathbb{Q}$. -/
def ratPlaneCoordFiltration : FiniteFiltration ℚ (Fin 2 → ℚ) 2 where
  toOrderHom :=
    { toFun := ![⊥, LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 1), ⊤]
      monotone' := Fin.forall_fin_succ.mpr
        ⟨fun _ _ ↦ bot_le, Fin.forall_fin_two.mpr
          ⟨Fin.forall_fin_succ.mpr ⟨fun h ↦ absurd h (by decide),
             Fin.forall_fin_two.mpr ⟨fun _ ↦ le_rfl, fun _ ↦ le_top⟩⟩,
           Fin.forall_fin_succ.mpr ⟨fun h ↦ absurd h (by decide),
             Fin.forall_fin_two.mpr ⟨fun h ↦ absurd h (by decide), fun _ ↦ le_rfl⟩⟩⟩⟩ }
  bot_eq := rfl
  top_eq := rfl

/-- Definitional unfolding of `ratPlaneCoordFiltration`. -/
theorem ratPlaneCoordFiltration_def (k : Fin 3) :
    ratPlaneCoordFiltration k =
      (![⊥, LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 1), ⊤] : Fin 3 → _) k :=
  rfl

private theorem finrank_ker_proj_ratPlane (i : Fin 2) :
    Module.finrank ℚ (LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) i)) = 1 := by
  revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · let e : LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 0) ≃ₗ[ℚ] ℚ :=
      { toFun := fun x ↦ x.val 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        invFun := fun q ↦ ⟨![0, q], rfl⟩
        left_inv := fun ⟨_, hv⟩ ↦ Subtype.ext (funext (Fin.forall_fin_two.mpr ⟨hv.symm, rfl⟩))
        right_inv := fun _ ↦ rfl }
    rw [e.finrank_eq, Module.finrank_self]
  · let e : LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 1) ≃ₗ[ℚ] ℚ :=
      { toFun := fun x ↦ x.val 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        invFun := fun q ↦ ⟨![q, 0], rfl⟩
        left_inv := fun ⟨_, hv⟩ ↦ Subtype.ext (funext (Fin.forall_fin_two.mpr ⟨rfl, hv.symm⟩))
        right_inv := fun _ ↦ rfl }
    rw [e.finrank_eq, Module.finrank_self]

/-- Every step multiplicity of `ratPlaneCoordFiltration` equals `1`. -/
@[simp, grind =] theorem stepMultiplicity_ratPlaneCoordFiltration (i : Fin 2) :
    ratPlaneCoordFiltration.stepMultiplicity i = 1 := by
  revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [FiniteFiltration.stepMultiplicity_def]
    have h1 : Module.finrank ℚ (ratPlaneCoordFiltration 1) = 1 := finrank_ker_proj_ratPlane 1
    have h0 : Module.finrank ℚ (ratPlaneCoordFiltration 0) = 0 := by simp
    exact Nat.sub_eq_of_eq_add (by simpa [h0] using h1)
  · rw [FiniteFiltration.stepMultiplicity_def]
    have h2 : Module.finrank ℚ (ratPlaneCoordFiltration 2) = 2 := by
      change Module.finrank ℚ (ratPlaneCoordFiltration (Fin.last 2)) = 2
      rw [ratPlaneCoordFiltration.apply_last, finrank_top, Module.finrank_fin_fun]
    have h1 : Module.finrank ℚ (ratPlaneCoordFiltration 1) = 1 := finrank_ker_proj_ratPlane 1
    change Module.finrank ℚ (ratPlaneCoordFiltration 2) -
      Module.finrank ℚ (ratPlaneCoordFiltration 1) = 1
    omega

/-- Antitone opposite subspace family $\top \ge \{v \mid v(0) = 0\} \ge \bot$ on
$\mathrm{Fin}\,2 \to \mathbb{Q}$. -/
def ratPlaneOppositeFamily : Fin 3 → Submodule ℚ (Fin 2 → ℚ) :=
  ![⊤, LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 0), ⊥]

/-- Definitional unfolding of `ratPlaneOppositeFamily`. -/
theorem ratPlaneOppositeFamily_def (k : Fin 3) :
    ratPlaneOppositeFamily k =
      (![⊤, LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 0), ⊥] : Fin 3 → _) k :=
  rfl

/-- Initial term `ratPlaneOppositeFamily 0 = ⊤`. -/
@[simp, grind =] theorem ratPlaneOppositeFamily_zero : ratPlaneOppositeFamily 0 = ⊤ := rfl

private theorem antitone_ratPlaneOppositeFamily : Antitone ratPlaneOppositeFamily :=
  Fin.forall_fin_succ.mpr
    ⟨fun _ _ ↦ le_top, Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_succ.mpr ⟨fun h ↦ absurd h (by decide),
         Fin.forall_fin_two.mpr ⟨fun _ ↦ le_rfl, fun _ ↦ bot_le⟩⟩,
       Fin.forall_fin_succ.mpr ⟨fun h ↦ absurd h (by decide),
         Fin.forall_fin_two.mpr ⟨fun h ↦ absurd h (by decide), fun _ ↦ le_rfl⟩⟩⟩⟩

private theorem stepMultiplicity_restrict_ratPlaneOpposite_one_zero :
    (ratPlaneCoordFiltration.restrict (ratPlaneOppositeFamily 1)).stepMultiplicity 0 = 0 := by
  have hbot : ratPlaneCoordFiltration.restrict (ratPlaneOppositeFamily 1) 1 = ⊥ := by
    ext ⟨v, hv₀⟩
    have hv₀' : v 0 = 0 := hv₀
    change v 1 = 0 ↔ (⟨v, hv₀⟩ : ratPlaneOppositeFamily 1) = 0
    rw [Subtype.ext_iff]
    exact ⟨fun hv₁ ↦ funext (Fin.forall_fin_two.mpr ⟨hv₀', hv₁⟩), fun hv ↦ congrFun hv 1⟩
  rw [FiniteFiltration.stepMultiplicity_def]
  change Module.finrank ℚ (ratPlaneCoordFiltration.restrict (ratPlaneOppositeFamily 1) 1) -
    Module.finrank ℚ (ratPlaneCoordFiltration.restrict (ratPlaneOppositeFamily 1) 0) = 0
  rw [hbot, finrank_bot]; simp

private theorem stepMultiplicity_restrict_ratPlaneOpposite_one_one :
    (ratPlaneCoordFiltration.restrict (ratPlaneOppositeFamily 1)).stepMultiplicity 1 = 1 := by
  have hsum :=
    (ratPlaneCoordFiltration.restrict (ratPlaneOppositeFamily 1)).sum_stepMultiplicity_eq_finrank
  rw [Fin.sum_univ_two, stepMultiplicity_restrict_ratPlaneOpposite_one_zero] at hsum
  have hdim : Module.finrank ℚ (ratPlaneOppositeFamily 1) = 1 := finrank_ker_proj_ratPlane 0
  omega

/-- Monotone step thresholds $t = (2, 4)$ on `Fin 2`. -/
def ratPlaneStepThreshold : Fin 2 →o ℝ where
  toFun := ![2, 4]
  monotone' := Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨fun _ ↦ le_rfl, fun _ ↦ by norm_num⟩,
     Fin.forall_fin_two.mpr ⟨fun h ↦ absurd h (by decide), fun _ ↦ le_rfl⟩⟩

/-- Definitional unfolding of `ratPlaneStepThreshold`. -/
theorem ratPlaneStepThreshold_def (i : Fin 2) :
    ratPlaneStepThreshold i = (![2, 4] : Fin 2 → ℝ) i := rfl

/-- Compatibility bound $p(q) \le t(i)$ when restricted step multiplicity is positive. -/
theorem ratPlaneOppositeThreshold_le (i : Fin 2) (q : Fin 3)
    (hpos : 0 < (ratPlaneCoordFiltration.restrict (ratPlaneOppositeFamily q)).stepMultiplicity i) :
    (![1, 3, 5] : Fin 3 → ℝ) q ≤ ratPlaneStepThreshold i := by
  revert i hpos; revert q
  refine Fin.forall_fin_succ.mpr ⟨?_, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · exact Fin.forall_fin_two.mpr ⟨fun _ ↦ by norm_num [ratPlaneStepThreshold_def],
      fun _ ↦ by norm_num [ratPlaneStepThreshold_def]⟩
  · refine Fin.forall_fin_two.mpr ⟨fun hpos ↦ ?_, fun _ ↦ by norm_num [ratPlaneStepThreshold_def]⟩
    change 0 < (ratPlaneCoordFiltration.restrict (ratPlaneOppositeFamily 1)).stepMultiplicity 0
      at hpos
    rw [stepMultiplicity_restrict_ratPlaneOpposite_one_zero] at hpos
    exact absurd hpos (lt_irrefl 0)
  · intro i hpos
    change 0 < (ratPlaneCoordFiltration.restrict ⊥).stepMultiplicity i at hpos
    rw [FiniteFiltration.stepMultiplicity_restrict_bot] at hpos
    exact absurd hpos (lt_irrefl 0)

/-- Concrete two-dimensional opposite-filtration `Submodule.DeathElderPairing` on
$\mathrm{Fin}\,2 \to \mathbb{Q}$ realizing the interleaved intervals $(1, 2)$ and $(3, 4)$. -/
noncomputable def ratPlaneDeathElderPairing : DeathElderPairing ℚ (Fin 2 → ℚ) 2 :=
  DeathElderPairing.ofOppositeFiltration ratPlaneCoordFiltration ratPlaneStepThreshold
    ratPlaneOppositeFamily ratPlaneOppositeFamily_zero ![1, 3, 5] ratPlaneOppositeThreshold_le

/-- Definitional unfolding of `ratPlaneDeathElderPairing`. -/
lemma ratPlaneDeathElderPairing_def :
    ratPlaneDeathElderPairing =
      DeathElderPairing.ofOppositeFiltration ratPlaneCoordFiltration ratPlaneStepThreshold
        ratPlaneOppositeFamily ratPlaneOppositeFamily_zero ![1, 3, 5]
        ratPlaneOppositeThreshold_le := rfl

/-- Underlying filtration of `ratPlaneDeathElderPairing` is `ratPlaneCoordFiltration`. -/
@[simp, grind =]
lemma ratPlaneDeathElderPairing_filtration :
    ratPlaneDeathElderPairing.filtration = ratPlaneCoordFiltration := rfl

/-- Step thresholds of `ratPlaneDeathElderPairing` equal `ratPlaneStepThreshold`. -/
@[simp, grind =]
lemma ratPlaneDeathElderPairing_stepThreshold :
    ratPlaneDeathElderPairing.stepThreshold = ratPlaneStepThreshold := rfl

/-- Concrete two-dimensional `Submodule.BirthElderPairing` on $\mathrm{Fin}\,2 \to \mathbb{Q}$
pairing step thresholds $(2, 4)$ with death thresholds $(3, 5)$. -/
def ratPlaneBirthElderPairing : BirthElderPairing ℚ (Fin 2 → ℚ) 2 where
  filtration := ratPlaneCoordFiltration
  stepThreshold := ratPlaneStepThreshold
  partnerThreshold s := (![3, 5] : Fin 2 → ℝ) s.1
  stepThreshold_le_partner := fun ⟨i, _⟩ ↦ by
    revert i
    exact Fin.forall_fin_two.mpr ⟨by norm_num [ratPlaneStepThreshold_def],
      by norm_num [ratPlaneStepThreshold_def]⟩

/-- Componentwise characterization of `ratPlaneBirthElderPairing`. -/
lemma ratPlaneBirthElderPairing_def :
    ratPlaneBirthElderPairing.filtration = ratPlaneCoordFiltration ∧
      ratPlaneBirthElderPairing.stepThreshold = ratPlaneStepThreshold ∧
      ∀ s, ratPlaneBirthElderPairing.partnerThreshold s = (![3, 5] : Fin 2 → ℝ) s.1 :=
  ⟨rfl, rfl, fun _ ↦ rfl⟩

/-- Underlying filtration of `ratPlaneBirthElderPairing` is `ratPlaneCoordFiltration`. -/
@[simp, grind =]
lemma ratPlaneBirthElderPairing_filtration :
    ratPlaneBirthElderPairing.filtration = ratPlaneCoordFiltration := rfl

/-- Step thresholds of `ratPlaneBirthElderPairing` equal `ratPlaneStepThreshold`. -/
@[simp, grind =]
lemma ratPlaneBirthElderPairing_stepThreshold :
    ratPlaneBirthElderPairing.stepThreshold = ratPlaneStepThreshold := rfl

/-- Partner threshold of `ratPlaneBirthElderPairing` at slot `s` is `![3, 5] s.1`. -/
@[simp, grind =]
lemma ratPlaneBirthElderPairing_partnerThreshold
    (s : ratPlaneBirthElderPairing.filtration.StepSlot) :
    ratPlaneBirthElderPairing.partnerThreshold s = (![3, 5] : Fin 2 → ℝ) s.1 := rfl

/-- Non-vacuity witness on the two-dimensional `[Nontrivial]` vector space
$\mathrm{Fin}\,2 \to \mathbb{Q}$: `ratPlaneDeathElderPairing` realizes both off-diagonal
persistence intervals $(1, 2)$ at step $0$ and $(3, 4)$ at step $1$. -/
theorem exists_offDiagonal_points_ratPlaneDeathElderPairing :
    (∃ s₀ : ratPlaneDeathElderPairing.filtration.StepSlot,
      s₀.1 = 0 ∧ ratPlaneDeathElderPairing.pointFamily s₀ = (1, 2)) ∧
    (∃ s₁ : ratPlaneDeathElderPairing.filtration.StepSlot,
      s₁.1 = 1 ∧ ratPlaneDeathElderPairing.pointFamily s₁ = (3, 4)) := by
  have h0 : 0 < ratPlaneCoordFiltration.stepMultiplicity 0 := by simp
  have h1 : 0 < ratPlaneCoordFiltration.stepMultiplicity 1 := by simp
  have hk₀ : ratPlaneCoordFiltration.oppositePartnerIndex ratPlaneOppositeFamily
      ratPlaneOppositeFamily_zero ⟨0, ⟨0, h0⟩⟩ = 0 := by
    refine le_antisymm ?_ (Fin.zero_le _)
    by_contra! hgt
    have hlt := (ratPlaneCoordFiltration.lt_stepMultiplicity_restrict_iff
      ratPlaneOppositeFamily ratPlaneOppositeFamily_zero
      antitone_ratPlaneOppositeFamily ⟨0, ⟨0, h0⟩⟩ 1).mpr hgt
    rw [stepMultiplicity_restrict_ratPlaneOpposite_one_zero] at hlt
    exact lt_irrefl 0 hlt
  have hk₁ : ratPlaneCoordFiltration.oppositePartnerIndex ratPlaneOppositeFamily
      ratPlaneOppositeFamily_zero ⟨1, ⟨0, h1⟩⟩ = 1 := by
    apply le_antisymm
    · by_contra! hgt
      have hlt := (ratPlaneCoordFiltration.lt_stepMultiplicity_restrict_iff
        ratPlaneOppositeFamily ratPlaneOppositeFamily_zero
        antitone_ratPlaneOppositeFamily ⟨1, ⟨0, h1⟩⟩ 2).mpr hgt
      change 0 < (ratPlaneCoordFiltration.restrict ⊥).stepMultiplicity 1 at hlt
      rw [FiniteFiltration.stepMultiplicity_restrict_bot] at hlt
      exact lt_irrefl 0 hlt
    · refine (ratPlaneCoordFiltration.lt_stepMultiplicity_restrict_iff
        ratPlaneOppositeFamily ratPlaneOppositeFamily_zero
        antitone_ratPlaneOppositeFamily ⟨1, ⟨0, h1⟩⟩ 1).mp ?_
      change 0 < (ratPlaneCoordFiltration.restrict (ratPlaneOppositeFamily 1)).stepMultiplicity 1
      rw [stepMultiplicity_restrict_ratPlaneOpposite_one_one]
      exact Nat.zero_lt_one
  refine ⟨⟨⟨0, ⟨0, h0⟩⟩, rfl, ?_⟩, ⟨⟨1, ⟨0, h1⟩⟩, rfl, ?_⟩⟩
  · change ((![1, 3, 5] : Fin 3 → ℝ)
        (ratPlaneCoordFiltration.oppositePartnerIndex ratPlaneOppositeFamily
          ratPlaneOppositeFamily_zero ⟨0, ⟨0, h0⟩⟩), ratPlaneStepThreshold 0) = (1, 2)
    rw [hk₀]; rfl
  · change ((![1, 3, 5] : Fin 3 → ℝ)
        (ratPlaneCoordFiltration.oppositePartnerIndex ratPlaneOppositeFamily
          ratPlaneOppositeFamily_zero ⟨1, ⟨0, h1⟩⟩), ratPlaneStepThreshold 1) = (3, 4)
    rw [hk₁]; rfl

end RatPlaneWitness

end Submodule
