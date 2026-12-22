module

public import PaperLib.Algebra.SkewBrace.Trifactorized

/-!
# Minimal Finite Skew Left Braces and Cauchy's Theorem

This module develops the minimal-subbrace theory and Cauchy's theorem for finite skew left
braces:

1. **Additive subgroups of trivial braces, subbrace transport, and minimal subbraces**:
   every additive subgroup of a trivial skew left brace forms a subbrace
   (`SkewLeftBrace.Subbrace.ofAddSubgroupOfIsTrivial`), injective homomorphisms induce subbrace
   equivalences (`SkewLeftBrace.Subbrace.equivMapOfInjective`), and every nontrivial finite skew
   left brace contains a minimal nontrivial subbrace (`SkewLeftBrace.exists_minimal_subbrace`).
2. **The $\lambda$-fixed additive-center subbrace**:
   `SkewLeftBrace.lambdaFixedAddCenterSubbrace` collects the additive-central elements fixed by
   all $\lambda_a$; it is always a trivial subbrace
   (`SkewLeftBrace.isTrivial_lambdaFixedAddCenterSubbrace`), and is nontrivial whenever both
   $(A, \cdot)$ and $(A, +)$ are finite nontrivial $p$-groups
   (`SkewLeftBrace.lambdaFixedAddCenterSubbrace_ne_bot_of_isPGroup`).
3. **Classification of minimal nontrivial finite skew left braces**:
   the Ballester-Bolinches--Esteban-Romero--Jiménez-Seral--Pérez-Calabuig theorem proving that
   every minimal nontrivial finite skew left brace is trivial of prime order $p$, with both
   $(A, +)$ and $(A, \cdot)$ cyclic, and isomorphic to `TrivialSkewLeftBrace (ZMod p)`
   (`SkewLeftBraceEquiv.ofIsTrivialOfPrimeCard`,
   `SkewLeftBrace.isTrivial_and_prime_card_of_minimal`).
4. **Cauchy's theorem for finite skew left braces**:
   for every prime $p \mid |A|$, a finite skew left brace $A$ contains a trivial subbrace of order
   $p$ isomorphic to `TrivialSkewLeftBrace (ZMod p)`
   (`SkewLeftBrace.exists_subbrace_card_eq_prime`).
5. **Domain-authentic `[Nontrivial]` witnesses**:
   `TrivialSkewLeftBrace (ZMod 3)` as a minimal nontrivial skew left brace, and `ZMod4LeftBrace`
   as a nontrivial non-minimal brace exhibiting an explicit proper nontrivial subbrace `{0, 2}`
   isomorphic to `TrivialSkewLeftBrace (ZMod 2)` witnessing Cauchy's theorem at $p = 2$.

## Main declarations

- `SkewLeftBrace.Subbrace.ofAddSubgroupOfIsTrivial`,
  `SkewLeftBrace.Subbrace.mem_ofAddSubgroupOfIsTrivial`,
  `SkewLeftBrace.Subbrace.toAddSubgroup_ofAddSubgroupOfIsTrivial`,
  `SkewLeftBrace.Subbrace.equivMapOfInjective`, `SkewLeftBrace.Subbrace.map_subtype_le`,
  `SkewLeftBrace.isTrivial_of_equiv`, `SkewLeftBrace.isTrivial_congr`,
  `SkewLeftBrace.exists_minimal_subbrace`, `SkewLeftBrace.subbrace_eq_bot_or_eq_top_of_prime_card`.
- `SkewLeftBrace.lambdaFixedAddCenterSubbrace`,
  `SkewLeftBrace.lambdaFixedAddCenterSubbrace_def`,
  `SkewLeftBrace.mem_lambdaFixedAddCenterSubbrace`,
  `SkewLeftBrace.isTrivial_lambdaFixedAddCenterSubbrace`,
  `SkewLeftBrace.lambdaFixedAddCenterSubbrace_ne_bot_of_isPGroup`.
- `SkewLeftBraceEquiv.ofIsTrivialOfPrimeCard`,
  `SkewLeftBraceEquiv.toAdd_ofIsTrivialOfPrimeCard_apply`,
  `SkewLeftBrace.isTrivial_and_prime_card_of_minimal`.
- `SkewLeftBrace.exists_subbrace_card_eq_prime`.
- `SkewLeftBrace.trivialZMod3_minimal_witness`,
  `SkewLeftBrace.zmod4LeftBrace_proper_subbrace_cauchy_witness`.

## References

* A. Ballester-Bolinches, P. Pérez-Altarriba, V. Pérez-Calabuig, *On finite trifactorised groups
  and Sylow and Hall theorems for skew braces*, arXiv:2606.24977 (2026) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace SkewLeftBrace

open PaperLib
open PaperLib.SkewLeftBrace

/-! ### 1. Additive Subgroups of Trivial Braces, Transport, and Minimal Subbraces -/

section SubbraceSingle

variable {A : Type*} [SkewLeftBrace A]

namespace Subbrace

/-- Every additive subgroup $H \le (A, +)$ of a trivial skew left brace $A$ forms a subbrace
with the same carrier. -/
def ofAddSubgroupOfIsTrivial (hA : IsTrivial A) (H : AddSubgroup A) : Subbrace A where
  carrier := H
  zero_mem' := H.zero_mem
  add_mem' := H.add_mem
  neg_mem' := H.neg_mem
  mul_mem' hx hy := (hA _ _).symm ▸ H.add_mem hx hy
  inv_mem' {a} ha := by
    have hinv : a⁻¹ = -a := by
      apply mul_right_cancel (b := a)
      rw [inv_mul_cancel, one_eq_zero, hA, neg_add_cancel]
    exact hinv.symm ▸ H.neg_mem ha

@[simp, grind =]
theorem mem_ofAddSubgroupOfIsTrivial (hA : IsTrivial A) (H : AddSubgroup A) {x : A} :
    x ∈ ofAddSubgroupOfIsTrivial hA H ↔ x ∈ H :=
  Iff.rfl

@[simp, grind =]
theorem toAddSubgroup_ofAddSubgroupOfIsTrivial (hA : IsTrivial A) (H : AddSubgroup A) :
    (ofAddSubgroupOfIsTrivial hA H).toAddSubgroup = H :=
  rfl

/-- The image of a subbrace `T : Subbrace M` along `M.subtype` is contained in `M`. -/
theorem map_subtype_le (M : Subbrace A) (T : Subbrace M) : T.map M.subtype ≤ M := by
  rintro _ ⟨y, _, rfl⟩
  exact y.property

end Subbrace

/-- In a skew left brace of prime cardinality, every subbrace is either `⊥` or `⊤`. -/
theorem subbrace_eq_bot_or_eq_top_of_prime_card (hp : (Nat.card A).Prime) (S : Subbrace A) :
    S = ⊥ ∨ S = ⊤ := by
  have hpFact : Fact (Nat.card A).Prime := ⟨hp⟩
  rcases S.toSubgroup.eq_bot_or_eq_top_of_prime_card with hbot | htop
  · left
    exact Subbrace.toSubgroup_injective (hbot.trans Subbrace.toSubgroup_bot.symm)
  · right
    exact Subbrace.toSubgroup_injective (htop.trans Subbrace.toSubgroup_top.symm)

private lemma natCard_subbrace_bot : Nat.card (⊥ : Subbrace A) = 1 := by
  let uBot : Unique (⊥ : Subbrace A) :=
    ⟨⟨⟨0, Subbrace.mem_bot.mpr rfl⟩⟩, fun u ↦ Subtype.ext (Subbrace.mem_bot.mp u.property)⟩
  exact Nat.card_unique

private lemma dvd_natCard_of_isSylowSubbrace {p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ Nat.card A) {P : Subbrace A} (hP : P.IsSylowSubbrace p) :
    p ∣ Nat.card P := by
  have hmul_idx : Nat.card P * P.index = Nat.card A := by
    have h1 : Nat.card P.toSubgroup = Nat.card P := rfl
    rw [Subbrace.index_def, ← h1]
    exact P.toSubgroup.card_mul_index
  have hnot_dvd : ¬ p ∣ P.index :=
    ((Subbrace.isHallPiSubbrace_iff {p} P).mp ((Subbrace.isSylowSubbrace_iff p P).mp hP)).2.2
      p hp (Set.mem_singleton p)
  exact (hp.dvd_mul.mp (hmul_idx.symm ▸ hdvd)).resolve_right hnot_dvd

end SubbraceSingle

section SubbraceTransport

variable {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]

/-- An injective skew left brace homomorphism $f : A \to B$ restricts to a skew left brace
isomorphism between any subbrace $S$ of $A$ and its image `S.map f`. -/
noncomputable def Subbrace.equivMapOfInjective (S : Subbrace A) (f : SkewLeftBraceHom A B)
    (hf : Function.Injective f) : SkewLeftBraceEquiv S (S.map f) :=
  SkewLeftBraceEquiv.ofBijective
    { toFun := fun x ↦ ⟨f x.val, ⟨x.val, x.property, rfl⟩⟩
      map_zero' := Subtype.ext f.map_zero
      map_add' := fun x y ↦ Subtype.ext (f.map_add x.val y.val)
      map_one' := Subtype.ext f.map_one
      map_mul' := fun x y ↦ Subtype.ext (f.map_mul x.val y.val) }
    ⟨fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h)),
     fun ⟨_, a, ha, hEq⟩ ↦ ⟨⟨a, ha⟩, Subtype.ext hEq⟩⟩

@[simp, grind =]
theorem Subbrace.equivMapOfInjective_apply (S : Subbrace A) (f : SkewLeftBraceHom A B)
    (hf : Function.Injective f) (x : S) :
    (Subbrace.equivMapOfInjective S f hf x : B) = f x.val :=
  rfl

/-- Skew left brace triviality transfers forward along a `SkewLeftBraceEquiv`. -/
theorem isTrivial_of_equiv (e : SkewLeftBraceEquiv A B) (hA : IsTrivial A) : IsTrivial B := by
  intro x y
  exact e.symm.toMulEquiv.injective (by
    change e.symm (x * y) = e.symm (x + y)
    rw [e.symm.map_mul, e.symm.map_add, hA])

/-- Skew left brace isomorphisms preserve `SkewLeftBrace.IsTrivial`. -/
theorem isTrivial_congr (e : SkewLeftBraceEquiv A B) : IsTrivial A ↔ IsTrivial B :=
  ⟨isTrivial_of_equiv e, isTrivial_of_equiv e.symm⟩

end SubbraceTransport

section MinimalSubbrace

variable {A : Type*} [SkewLeftBrace A]

/-- Every nontrivial finite skew left brace $A$ contains a minimal nontrivial subbrace $M \ne \bot$,
meaning $M$ itself has no proper nontrivial subbraces. -/
theorem exists_minimal_subbrace [Finite A] [Nontrivial A] :
    ∃ M : Subbrace A, M ≠ ⊥ ∧ ∀ T : Subbrace M, T = ⊥ ∨ T = ⊤ := by
  classical
  have hFinSub : Finite (Subbrace A) :=
    Finite.of_injective (fun S : Subbrace A ↦ (S : Set A)) SetLike.coe_injective
  have htop_ne : (⊤ : Subbrace A) ≠ ⊥ := by
    intro h
    obtain ⟨a, ha⟩ := exists_ne (0 : A)
    have hmem : a ∈ (⊥ : Subbrace A) := h ▸ Subbrace.mem_top a
    exact ha (Subbrace.mem_bot.mp hmem)
  have hwf : WellFounded ((· < ·) : Subbrace A → Subbrace A → Prop) :=
    Finite.wellFounded_of_trans_of_irrefl _
  obtain ⟨M, hM_ne, hM_min⟩ := hwf.has_min {S : Subbrace A | S ≠ ⊥} ⟨⊤, htop_ne⟩
  refine ⟨M, hM_ne, fun T ↦ ?_⟩
  have hK_le : T.map M.subtype ≤ M := Subbrace.map_subtype_le M T
  rcases eq_or_ne (T.map M.subtype) ⊥ with hbot | hne
  · left
    rw [eq_bot_iff]
    intro y hy
    have hmem : M.subtype y ∈ (⊥ : Subbrace A) :=
      hbot ▸ (Subbrace.mem_map.mpr ⟨y, hy, rfl⟩)
    rw [Subbrace.mem_bot]
    exact M.subtype_injective (Subbrace.mem_bot.mp hmem)
  · right
    have hK_eq : T.map M.subtype = M :=
      (lt_or_eq_of_le hK_le).resolve_left (hM_min _ hne)
    rw [eq_top_iff]
    intro y _
    have hy_mem : (y : A) ∈ T.map M.subtype := by rw [hK_eq]; exact y.property
    obtain ⟨z, hz, hz_eq⟩ := Subbrace.mem_map.mp hy_mem
    have hzy : z = y := M.subtype_injective hz_eq
    exact hzy ▸ hz

end MinimalSubbrace

/-! ### 2. The $\lambda$-Fixed Additive-Center Subbrace -/

section LambdaFixedAddCenter

variable {A : Type*} [SkewLeftBrace A]

private lemma lambdaFun_mem_addCenter (a : A) {z : A} (hz : z ∈ AddSubgroup.center A) :
    lambdaFun a z ∈ AddSubgroup.center A := by
  rw [AddSubgroup.mem_center_iff] at hz ⊢
  intro b
  apply (lambdaAddAut a).symm.injective
  change lambdaFun a⁻¹ (b + lambdaFun a z) = lambdaFun a⁻¹ (lambdaFun a z + b)
  rw [lambdaFun_add, lambdaFun_add, lambdaFun_inv_self, hz]

variable (A) in
/-- The **$\lambda$-fixed additive-center subbrace** of $A$, consisting of all elements
$z \in Z(A, +)$ satisfying $\lambda_a(z) = z$ for every $a \in A$. -/
def lambdaFixedAddCenterSubbrace : Subbrace A where
  carrier := {z : A | z ∈ AddSubgroup.center A ∧ ∀ a : A, lambdaFun a z = z}
  zero_mem' := ⟨AddSubgroup.zero_mem _, fun a ↦ lambdaFun_zero_right a⟩
  add_mem' hx hy := ⟨AddSubgroup.add_mem _ hx.1 hy.1, fun a ↦ by
    rw [lambdaFun_add, hx.2 a, hy.2 a]⟩
  neg_mem' hx := ⟨AddSubgroup.neg_mem _ hx.1, fun a ↦ by
    rw [lambdaFun_neg, hx.2 a]⟩
  mul_mem' {x y} hx hy := by
    have hxy : x * y = x + y := by rw [mul_eq_add_lambdaFun, hy.2 x]
    exact hxy.symm ▸ ⟨AddSubgroup.add_mem _ hx.1 hy.1, fun a ↦ by
      rw [lambdaFun_add, hx.2 a, hy.2 a]⟩
  inv_mem' {x} hx := by
    have hneg : ∀ a : A, lambdaFun a (-x) = -x := fun a ↦ by rw [lambdaFun_neg, hx.2 a]
    have hinv : x⁻¹ = -x := by rw [inv_eq_lambdaFun_inv_neg, hneg x⁻¹]
    exact hinv.symm ▸ ⟨AddSubgroup.neg_mem _ hx.1, hneg⟩

variable (A) in
/-- Carrier description of `SkewLeftBrace.lambdaFixedAddCenterSubbrace`. -/
theorem lambdaFixedAddCenterSubbrace_def :
    (lambdaFixedAddCenterSubbrace A : Set A) =
      {z : A | z ∈ AddSubgroup.center A ∧ ∀ a : A, lambdaFun a z = z} :=
  rfl

@[simp, grind =]
theorem mem_lambdaFixedAddCenterSubbrace {z : A} :
    z ∈ lambdaFixedAddCenterSubbrace A ↔
      z ∈ AddSubgroup.center A ∧ ∀ a : A, lambdaFun a z = z :=
  Iff.rfl

variable (A) in
/-- The $\lambda$-fixed additive-center subbrace `lambdaFixedAddCenterSubbrace A` is always
trivial as a skew left brace. -/
theorem isTrivial_lambdaFixedAddCenterSubbrace :
    IsTrivial (lambdaFixedAddCenterSubbrace A) := by
  intro x y
  apply Subtype.ext
  change x.val * y.val = x.val + y.val
  rw [mul_eq_add_lambdaFun, (mem_lambdaFixedAddCenterSubbrace.mp y.property).2 x.val]

/-- For a nontrivial finite skew left brace $A$ whose multiplicative group $(A, \cdot)$ and
additive group $(A, +)$ are both $p$-groups for a prime $p$, the subbrace
`lambdaFixedAddCenterSubbrace A` is nontrivial. -/
theorem lambdaFixedAddCenterSubbrace_ne_bot_of_isPGroup [Finite A] [Nontrivial A]
    {p : ℕ} (hp : p.Prime) (hMul : IsPGroup p A) (hAdd : IsPGroup p (Multiplicative A)) :
    lambdaFixedAddCenterSubbrace A ≠ ⊥ := by
  have hpFact : Fact p.Prime := ⟨hp⟩
  have hMultFin : Finite (Multiplicative A) := Finite.of_equiv A Multiplicative.ofAdd
  have hMultNt : Nontrivial (Multiplicative A) := Multiplicative.ofAdd.injective.nontrivial
  have hZMulNt : Nontrivial (Subgroup.center (Multiplicative A)) := hAdd.center_nontrivial
  have hZFin : Finite (AddSubgroup.center A) := Subtype.finite
  have hZNt : Nontrivial (AddSubgroup.center A) := by
    obtain ⟨w, hw⟩ := exists_ne (1 : Subgroup.center (Multiplicative A))
    have hw_ne0 : w.val.toAdd ≠ (0 : A) := fun h ↦
      hw (Subtype.ext (Multiplicative.toAdd.injective h))
    have hw_mem : w.val.toAdd ∈ AddSubgroup.center A := by
      rw [AddSubgroup.mem_center_iff]
      intro g
      exact congrArg Multiplicative.toAdd
        ((Subgroup.mem_center_iff.mp w.property) (Multiplicative.ofAdd g))
    exact ⟨⟨0, ⟨w.val.toAdd, hw_mem⟩, fun h ↦ hw_ne0 (congrArg Subtype.val h).symm⟩⟩
  have hPZ : IsPGroup p (Multiplicative (AddSubgroup.center A)) := by
    let ι : Multiplicative (AddSubgroup.center A) →* Multiplicative A :=
      (AddSubgroup.center A).subtype.toMultiplicative
    have hι_inj : Function.Injective ι := fun _ _ h ↦
      Multiplicative.toAdd.injective (Subtype.ext (congrArg Multiplicative.toAdd h))
    exact hAdd.of_injective ι hι_inj
  have hMultZFin : Finite (Multiplicative (AddSubgroup.center A)) :=
    Finite.of_equiv (AddSubgroup.center A) Multiplicative.ofAdd
  have hMultZNt : Nontrivial (Multiplicative (AddSubgroup.center A)) :=
    Multiplicative.ofAdd.injective.nontrivial
  have hp_dvd_card : p ∣ Nat.card (AddSubgroup.center A) := by
    obtain ⟨n, hn_pos, hn_eq⟩ := hPZ.nontrivial_iff_card.mp hMultZNt
    rw [Nat.card_congr Multiplicative.toAdd] at hn_eq
    exact hn_eq.symm ▸ dvd_pow_self p hn_pos.ne'
  let act : MulAction A (AddSubgroup.center A) :=
    { smul := fun a z ↦ ⟨lambdaFun a z.val, lambdaFun_mem_addCenter a z.property⟩
      one_smul := fun z ↦ Subtype.ext (lambdaFun_one z.val)
      mul_smul := fun a b z ↦ Subtype.ext (lambdaFun_mul a b z.val) }
  have h0_fixed : (0 : AddSubgroup.center A) ∈ MulAction.fixedPoints A (AddSubgroup.center A) := by
    rw [MulAction.mem_fixedPoints]
    intro a
    exact Subtype.ext (lambdaFun_zero_right a)
  obtain ⟨z₀, hz₀_fixed, hz₀_ne⟩ :=
    hMul.exists_fixed_point_of_prime_dvd_card_of_fixed_point
      (AddSubgroup.center A) hp_dvd_card h0_fixed
  have hz₀_mem : z₀.val ∈ lambdaFixedAddCenterSubbrace A := by
    rw [mem_lambdaFixedAddCenterSubbrace]
    refine ⟨z₀.property, fun a ↦ ?_⟩
    exact congrArg Subtype.val ((MulAction.mem_fixedPoints.mp hz₀_fixed) a)
  intro hbot
  rw [hbot, Subbrace.mem_bot] at hz₀_mem
  exact hz₀_ne (Subtype.ext hz₀_mem.symm)

end LambdaFixedAddCenter

/-! ### 3. Classification of Minimal Nontrivial Finite Skew Left Braces -/

end SkewLeftBrace

namespace SkewLeftBraceEquiv

open PaperLib
open PaperLib.SkewLeftBrace

/-- Canonical skew left brace isomorphism from any trivial skew left brace $A$ of prime cardinality
$p = |A|$ to `TrivialSkewLeftBrace (ZMod (Nat.card A))`. -/
noncomputable def ofIsTrivialOfPrimeCard {A : Type*} [SkewLeftBrace A]
    (hTriv : SkewLeftBrace.IsTrivial A) (hp : (Nat.card A).Prime) :
    SkewLeftBraceEquiv A (TrivialSkewLeftBrace (ZMod (Nat.card A))) :=
  let hpFact : Fact (Nat.card A).Prime := ⟨hp⟩
  let hcycAdd : IsAddCyclic A := isAddCyclic_of_prime_card (α := A) rfl
  let e₀ : A ≃+ ZMod (Nat.card A) := (zmodAddCyclicAddEquiv hcycAdd).symm
  let eAdd : A ≃+ TrivialSkewLeftBrace (ZMod (Nat.card A)) :=
    { toFun := fun a ↦ TrivialSkewLeftBrace.ofAdd (e₀ a)
      invFun := fun z ↦ e₀.symm z.toAdd
      left_inv := fun a ↦ e₀.symm_apply_apply a
      right_inv := fun z ↦ TrivialSkewLeftBrace.ext (e₀.apply_symm_apply z.toAdd)
      map_add' := fun a b ↦ TrivialSkewLeftBrace.ext (e₀.map_add a b) }
  { toAddEquiv := eAdd
    map_mul' := fun a b ↦ by
      change eAdd (a * b) = eAdd a * eAdd b
      rw [hTriv a b, eAdd.map_add, (TrivialSkewLeftBrace.isTrivial (eAdd a) (eAdd b)).symm] }

/-- Definitional expansion of `SkewLeftBraceEquiv.ofIsTrivialOfPrimeCard` on `toAdd`. -/
theorem toAdd_ofIsTrivialOfPrimeCard_apply {A : Type*} [SkewLeftBrace A]
    (hTriv : SkewLeftBrace.IsTrivial A) (hp : (Nat.card A).Prime) (a : A) :
    (ofIsTrivialOfPrimeCard hTriv hp a).toAdd =
      (let _ : Fact (Nat.card A).Prime := ⟨hp⟩
       (zmodAddCyclicAddEquiv (isAddCyclic_of_prime_card (α := A) rfl)).symm a) :=
  rfl

end SkewLeftBraceEquiv

namespace SkewLeftBrace

open PaperLib
open PaperLib.SkewLeftBrace

section MinimalClassification

/-- Every minimal nontrivial finite skew left brace $A$ (having no proper nontrivial subbraces) is
trivial of prime cardinality $p$, has cyclic additive and multiplicative groups, and is isomorphic
as a skew left brace to `TrivialSkewLeftBrace (ZMod (Nat.card A))`. -/
theorem isTrivial_and_prime_card_of_minimal {A : Type*} [SkewLeftBrace A]
    [Finite A] [Nontrivial A] (hmin : ∀ S : Subbrace A, S = ⊥ ∨ S = ⊤) :
    IsTrivial A ∧ (Nat.card A).Prime ∧
      IsCyclic (Multiplicative A) ∧ IsCyclic A ∧
      Nonempty (SkewLeftBraceEquiv A (TrivialSkewLeftBrace (ZMod (Nat.card A)))) := by
  let p : ℕ := (Nat.card A).minFac
  have hcard_ne_one : Nat.card A ≠ 1 := Finite.one_lt_card.ne'
  have hp : p.Prime := Nat.minFac_prime hcard_ne_one
  have hpFact : Fact p.Prime := ⟨hp⟩
  have hp_dvd : p ∣ Nat.card A := Nat.minFac_dvd (Nat.card A)
  obtain ⟨P, hP⟩ := exists_isSylowSubbrace (A := A) p hp
  have hp_dvd_P : p ∣ Nat.card P := dvd_natCard_of_isSylowSubbrace hp hp_dvd hP
  have hP_ne_bot : P ≠ ⊥ := by
    intro hbot
    subst hbot
    exact hp.not_dvd_one (natCard_subbrace_bot (A := A) ▸ hp_dvd_P)
  have hP_top : P = ⊤ := (hmin P).resolve_left hP_ne_bot
  have hMul : IsPGroup p A := by
    have hHall : P.toSubgroup.IsHallPiSubgroup {p} :=
      (Subbrace.isHallPiSubbrace_iff_subgroup_of_finite {p} P).mp
        ((Subbrace.isSylowSubbrace_iff p P).mp hP)
    have hPSub : IsPGroup p P.toSubgroup :=
      isPiGroup_singleton_iff_isPGroup.mp hHall.isPiGroup
    have htopSub : P.toSubgroup = ⊤ := hP_top ▸ Subbrace.toSubgroup_top
    exact (htopSub ▸ hPSub).of_equiv Subgroup.topEquiv
  have hAdd : IsPGroup p (Multiplicative A) := by
    have hHall : P.toAddSubgroup.toSubgroup.IsHallPiSubgroup {p} :=
      (Subbrace.isHallPiSubbrace_iff_addSubgroup_of_finite {p} P).mp
        ((Subbrace.isSylowSubbrace_iff p P).mp hP)
    have hPSub : IsPGroup p P.toAddSubgroup.toSubgroup :=
      isPiGroup_singleton_iff_isPGroup.mp hHall.isPiGroup
    have htopAdd : P.toAddSubgroup = ⊤ := hP_top ▸ Subbrace.toAddSubgroup_top
    have htopSub : P.toAddSubgroup.toSubgroup = ⊤ := by
      rw [htopAdd]
      rfl
    exact (htopSub ▸ hPSub).of_equiv Subgroup.topEquiv
  have hZ_ne_bot : lambdaFixedAddCenterSubbrace A ≠ ⊥ :=
    lambdaFixedAddCenterSubbrace_ne_bot_of_isPGroup hp hMul hAdd
  have hZ_top : lambdaFixedAddCenterSubbrace A = ⊤ :=
    (hmin (lambdaFixedAddCenterSubbrace A)).resolve_left hZ_ne_bot
  have hTriv : IsTrivial A := by
    intro a b
    have hb : b ∈ lambdaFixedAddCenterSubbrace A := hZ_top ▸ Subbrace.mem_top b
    rw [mul_eq_add_lambdaFun, (mem_lambdaFixedAddCenterSubbrace.mp hb).2 a]
  have hcard_eq : Nat.card A = p := by
    obtain ⟨x, hx⟩ := exists_ne (0 : A)
    have hx_mult : Multiplicative.ofAdd x ≠ 1 := fun h ↦
      hx (Multiplicative.ofAdd.injective h)
    have hp_dvd_ord : p ∣ addOrderOf x := by
      rw [← orderOf_ofAdd_eq_addOrderOf]
      exact hAdd.dvd_orderOf hx_mult
    have hord_ne : addOrderOf x ≠ 0 := (addOrderOf_pos x).ne'
    let y : A := (addOrderOf x / p) • x
    have hy_ord : addOrderOf y = p := by
      rw [addOrderOf_nsmul, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hp_dvd_ord),
        Nat.div_div_self hp_dvd_ord hord_ne]
    let H : AddSubgroup A := AddSubgroup.zmultiples y
    let S : Subbrace A := Subbrace.ofAddSubgroupOfIsTrivial hTriv H
    have hcardS : Nat.card S = p := by
      have heq : Nat.card S = Nat.card H :=
        Nat.card_congr (Equiv.refl (S : Set A))
      rw [heq, Nat.card_zmultiples y, hy_ord]
    have hS_ne_bot : S ≠ ⊥ := by
      intro hbot
      rw [hbot, natCard_subbrace_bot] at hcardS
      exact hp.ne_one hcardS.symm
    have hS_top : S = ⊤ := (hmin S).resolve_left hS_ne_bot
    have heqTop : Nat.card (⊤ : Subbrace A) = Nat.card A :=
      Nat.card_congr (Equiv.Set.univ A)
    rw [← heqTop, ← hS_top, hcardS]
  have hcard_prime : (Nat.card A).Prime := hcard_eq ▸ hp
  have hcardFact : Fact (Nat.card A).Prime := ⟨hcard_prime⟩
  have hcycMult : IsCyclic (Multiplicative A) :=
    isCyclic_of_prime_card (α := Multiplicative A) (Nat.card_congr Multiplicative.toAdd)
  have hcycMul : IsCyclic A := isCyclic_of_prime_card (α := A) rfl
  exact ⟨hTriv, hcard_prime, hcycMult, hcycMul,
    ⟨SkewLeftBraceEquiv.ofIsTrivialOfPrimeCard hTriv hcard_prime⟩⟩

end MinimalClassification

/-! ### 4. Cauchy's Theorem for Finite Skew Left Braces -/

section CauchyTheorem

/-- **Cauchy's theorem for finite skew left braces**: if $A$ is a finite skew left brace and $p$ is
a prime dividing $|A|$, then $A$ possesses a trivial subbrace $S$ of order $p$ isomorphic as a skew
left brace to `TrivialSkewLeftBrace (ZMod p)`. -/
theorem exists_subbrace_card_eq_prime {A : Type*} [SkewLeftBrace A] [Finite A]
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card A) :
    ∃ S : Subbrace A, Nat.card S = p ∧ IsTrivial S ∧
      Nonempty (SkewLeftBraceEquiv S (TrivialSkewLeftBrace (ZMod p))) := by
  have hpFact : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hP⟩ := exists_isSylowSubbrace (A := A) p hp
  have hp_dvd_P : p ∣ Nat.card P := dvd_natCard_of_isSylowSubbrace hp hdvd hP
  have hP_fin : Finite P := Subtype.finite
  have hP_lt : 1 < Nat.card P :=
    lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd Nat.card_pos hp_dvd_P)
  have hP_nt : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp hP_lt
  obtain ⟨M, hM_ne, hM_min⟩ := exists_minimal_subbrace (A := P)
  have hM_fin : Finite M := Subtype.finite
  have hM_nt : Nontrivial M := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    apply hM_ne
    rw [eq_bot_iff]
    intro x hx
    rw [Subbrace.mem_bot]
    exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : M) 0)
  obtain ⟨hM_triv, hq_prime, _, _, ⟨eMZ⟩⟩ := isTrivial_and_prime_card_of_minimal hM_min
  have hP_pgroup : IsPGroup p P := by
    have hHall : P.toSubgroup.IsHallPiSubgroup {p} :=
      (Subbrace.isHallPiSubbrace_iff_subgroup_of_finite {p} P).mp
        ((Subbrace.isSylowSubbrace_iff p P).mp hP)
    have hPSub : IsPGroup p P.toSubgroup :=
      isPiGroup_singleton_iff_isPGroup.mp hHall.isPiGroup
    let eP : P.toSubgroup ≃* P :=
      { toFun := fun x ↦ ⟨x.val, x.property⟩
        invFun := fun x ↦ ⟨x.val, x.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    exact hPSub.of_equiv eP
  have hq_eq_p : Nat.card M = p := by
    obtain ⟨k, hk⟩ := hP_pgroup.exists_card_eq
    have hdvd_M_P : Nat.card M ∣ Nat.card P := by
      have h1 : Nat.card M.toSubgroup = Nat.card M := rfl
      rw [← h1]
      exact Subgroup.card_subgroup_dvd_card M.toSubgroup
    rw [hk] at hdvd_M_P
    exact ((Nat.dvd_prime hp).mp (hq_prime.dvd_of_dvd_pow hdvd_M_P)).resolve_left
      hq_prime.ne_one
  let S : Subbrace A := M.map P.subtype
  let eMS : SkewLeftBraceEquiv M S :=
    Subbrace.equivMapOfInjective M P.subtype P.subtype_injective
  have hS_card : Nat.card S = p := by
    rw [← Nat.card_congr eMS.toEquiv, hq_eq_p]
  have hS_triv : IsTrivial S := isTrivial_of_equiv eMS hM_triv
  have eMZ' : SkewLeftBraceEquiv M (TrivialSkewLeftBrace (ZMod p)) :=
    hq_eq_p ▸ eMZ
  exact ⟨S, hS_card, hS_triv, ⟨eMS.symm.trans eMZ'⟩⟩

end CauchyTheorem

/-! ### 5. Domain-Authentic `[Nontrivial]` Witnesses -/

section Witnesses

/-- **Positive minimal-brace witness**: `TrivialSkewLeftBrace (ZMod 3)` is a nontrivial finite skew
left brace admitting no proper nontrivial subbraces. -/
theorem trivialZMod3_minimal_witness :
    Nontrivial (TrivialSkewLeftBrace (ZMod 3)) ∧
      ∀ S : Subbrace (TrivialSkewLeftBrace (ZMod 3)), S = ⊥ ∨ S = ⊤ := by
  have hcard : Nat.card (TrivialSkewLeftBrace (ZMod 3)) = 3 := by
    rw [Nat.card_congr (TrivialSkewLeftBrace.equiv (ZMod 3)), Nat.card_zmod]
  exact ⟨inferInstance,
    subbrace_eq_bot_or_eq_top_of_prime_card (by rw [hcard]; exact Nat.prime_three)⟩

/-- **Negative minimality & Cauchy witness**: `ZMod4LeftBrace` is nontrivial and fails the
no-proper-subbrace hypothesis, exhibiting the explicit proper nontrivial subbrace `{0, 2}` of
order $2$, which is trivial and isomorphic to `TrivialSkewLeftBrace (ZMod 2)` as witnessed by
Cauchy's theorem at $p = 2$. -/
theorem zmod4LeftBrace_proper_subbrace_cauchy_witness :
    Nontrivial ZMod4LeftBrace ∧
      ¬ (∀ S : Subbrace ZMod4LeftBrace, S = ⊥ ∨ S = ⊤) ∧
      ∃ S : Subbrace ZMod4LeftBrace,
        (S : Set ZMod4LeftBrace) = {ZMod4LeftBrace.mk 0, ZMod4LeftBrace.mk 2} ∧
        S ≠ ⊥ ∧ S ≠ ⊤ ∧ Nat.card S = 2 ∧ IsTrivial S ∧
        Nonempty (SkewLeftBraceEquiv S (TrivialSkewLeftBrace (ZMod 2))) := by
  let S : Subbrace ZMod4LeftBrace :=
    { carrier := {x : ZMod4LeftBrace | 2 * x.val = 0}
      zero_mem' := by
        change (2 : ZMod 4) * (0 : ZMod4LeftBrace).val = 0
        rw [ZMod4LeftBrace.val_zero]
        decide
      add_mem' := fun {a b} ha hb ↦ by
        change 2 * (a + b).val = 0
        rw [ZMod4LeftBrace.val_add]
        calc 2 * (a.val + b.val) = 2 * a.val + 2 * b.val := by ring
          _ = 0 := by rw [ha, hb, add_zero]
      neg_mem' := fun {a} ha ↦ by
        change 2 * (-a).val = 0
        rw [ZMod4LeftBrace.val_neg]
        calc 2 * (-a.val) = -(2 * a.val) := by ring
          _ = 0 := by rw [ha, neg_zero]
      mul_mem' := fun {a b} ha hb ↦ by
        change 2 * (a * b).val = 0
        rw [ZMod4LeftBrace.val_mul]
        calc 2 * (a.val + (1 + 2 * a.val) * b.val)
            = 2 * a.val + 2 * b.val + 2 * (2 * a.val) * b.val := by ring
          _ = 0 := by rw [ha, hb]; ring
      inv_mem' := fun {a} ha ↦ by
        change 2 * a⁻¹.val = 0
        rw [ZMod4LeftBrace.val_inv]
        calc 2 * (-a.val * (1 + 2 * a.val)) = -(2 * a.val) * (1 + 2 * a.val) := by ring
          _ = 0 := by rw [ha]; ring }
  have h02 : ∀ x : ZMod 4, 2 * x = 0 → x = 0 ∨ x = 2 := by decide
  have hS_carrier : (S : Set ZMod4LeftBrace) = {ZMod4LeftBrace.mk 0, ZMod4LeftBrace.mk 2} := by
    ext ⟨x⟩
    change 2 * x = 0 ↔ ZMod4LeftBrace.mk x = ZMod4LeftBrace.mk 0 ∨
      ZMod4LeftBrace.mk x = ZMod4LeftBrace.mk 2
    constructor
    · intro hx
      rcases h02 x hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (h | h) <;> cases h <;> decide
  have h2_mem : ZMod4LeftBrace.mk 2 ∈ S := by
    change (2 : ZMod 4) * 2 = 0
    decide
  have hS_ne_bot : S ≠ ⊥ := by
    intro h
    rw [h, Subbrace.mem_bot] at h2_mem
    have hv : (2 : ZMod 4) = 0 := congrArg ZMod4LeftBrace.val h2_mem
    revert hv
    decide
  have hS_ne_top : S ≠ ⊤ := by
    intro h
    have h1_mem : ZMod4LeftBrace.mk 1 ∈ S := h ▸ Subbrace.mem_top _
    change (2 : ZMod 4) * 1 = 0 at h1_mem
    revert h1_mem
    decide
  have hS_triv : IsTrivial S := by
    rintro ⟨⟨a⟩, ha⟩ ⟨⟨b⟩, _⟩
    apply Subtype.ext
    apply ZMod4LeftBrace.ext
    change a + (1 + 2 * a) * b = a + b
    have ha' : 2 * a = 0 := ha
    calc a + (1 + 2 * a) * b = a + b + (2 * a) * b := by ring
      _ = a + b := by rw [ha']; ring
  let e : SkewLeftBraceEquiv S (TrivialSkewLeftBrace (ZMod 2)) :=
    { toFun := fun x ↦ TrivialSkewLeftBrace.ofAdd (if x.val.val = 0 then 0 else 1)
      invFun := fun z ↦ ⟨ZMod4LeftBrace.mk (if z.toAdd = 0 then 0 else 2), by
        change 2 * (if z.toAdd = 0 then (0 : ZMod 4) else 2) = 0
        split_ifs <;> decide⟩
      left_inv := by
        rintro ⟨⟨x⟩, hx⟩
        apply Subtype.ext
        apply ZMod4LeftBrace.ext
        change (if (if x = 0 then (0 : ZMod 2) else 1) = 0 then (0 : ZMod 4) else 2) = x
        rcases h02 x hx with rfl | rfl <;> decide
      right_inv := by
        rintro ⟨z⟩
        apply TrivialSkewLeftBrace.ext
        change (if (if z = 0 then (0 : ZMod 4) else 2) = 0 then (0 : ZMod 2) else 1) = z
        revert z
        decide
      map_add' := by
        rintro ⟨⟨x⟩, hx⟩ ⟨⟨y⟩, hy⟩
        apply TrivialSkewLeftBrace.ext
        change (if x + y = 0 then (0 : ZMod 2) else 1) =
          (if x = 0 then 0 else 1) + (if y = 0 then 0 else 1)
        rcases h02 x hx with rfl | rfl <;> rcases h02 y hy with rfl | rfl <;> decide
      map_mul' := by
        rintro ⟨⟨x⟩, hx⟩ ⟨⟨y⟩, hy⟩
        apply TrivialSkewLeftBrace.ext
        change (if x + (1 + 2 * x) * y = 0 then (0 : ZMod 2) else 1) =
          (if x = 0 then 0 else 1) + (if y = 0 then 0 else 1)
        rcases h02 x hx with rfl | rfl <;> rcases h02 y hy with rfl | rfl <;> decide }
  have hS_card : Nat.card S = 2 := by
    rw [Nat.card_congr e.toEquiv, Nat.card_congr (TrivialSkewLeftBrace.equiv (ZMod 2)),
      Nat.card_zmod]
  refine ⟨inferInstance, fun hmin ↦ ?_, S, hS_carrier, hS_ne_bot, hS_ne_top, hS_card,
    hS_triv, ⟨e⟩⟩
  rcases hmin S with hbot | htop
  · exact hS_ne_bot hbot
  · exact hS_ne_top htop

end Witnesses

end SkewLeftBrace
