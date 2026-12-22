module

public import PaperLib.Algebra.Order.EffectAlgebra.Homogeneous
public import PaperLib.Algebra.Order.EffectAlgebra.Simplicial

/-!
# MV-Effect Algebras, Simplicial Coordinatization, and Sequential Products

This module develops Riesz, MV-, and Boolean effect algebras, their isomorphism invariance and
subclass hierarchy, the simplicial coordinatization theorem for finite Riesz and MV-effect algebras
(Foulis–Bennett 1994; Chovanec–Kôpka 1997; Jenčová–Pulmannová 2008), and Gudder–Greechie sequential
products on `PaperLib.EffectAlgebra`.

## Main declarations

- `PaperLib.EffectAlgebra.IsRieszEffectAlgebra`, `PaperLib.EffectAlgebra.IsMVEffectAlgebra`,
  `PaperLib.EffectAlgebra.IsBooleanEffectAlgebra`: Riesz decomposition effect algebras, MV-effect
  algebras, and Boolean effect algebras, with `EffectAlgIso` invariance and implications
  `IsBooleanEffectAlgebra → IsMVEffectAlgebra → IsRieszEffectAlgebra → IsHomogeneous`.
- `PaperLib.EffectAlgebra.IsSequentialProduct`,
  `PaperLib.EffectAlgebra.IsBooleanEffectAlgebra.exists_isSequentialProduct`: Gudder–Greechie
  sequential products `(S1)`–`(S5)` on `EffectAlgebra` and realization via Boolean meet.
- `PaperLib.EffectAlgebra.isMVEffectAlgebra_simplicialInterval`,
  `PaperLib.EffectAlgebra.isBooleanEffectAlgebra_simplicialInterval_iff`: every $E_{\mathbf{u}}$ is
  an MV-effect algebra, and $E_{\mathbf{u}}$ is Boolean iff $\forall i,\, u_i \le 1$.
- `PaperLib.EffectAlgebra.exists_simplicialInterval_iso_of_isRieszEffectAlgebra`,
  `PaperLib.EffectAlgebra.exists_simplicialInterval_iso_of_isMVEffectAlgebra`,
  `PaperLib.EffectAlgebra.isMVEffectAlgebra_iff_isRieszEffectAlgebra`: every finite Riesz
  (equivalently MV-) effect algebra is isomorphic to $E_{\mathbf{u}}$ for some
  $\mathbf{u} \in \mathbb{N}_{>0}^r$.

## References

* Joaquim Reizi Higuchi, *The first fatal axiom for weakened sequential products on finite
  MV-effect algebras: Local obstruction, exact low-rank classification, and the rank-one
  boundary case*, arXiv:2604.03324 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace EffectAlgebra

/-! ### 1. Riesz, MV-, and Boolean Effect Algebras & Sequential Products -/

section SubclassesAndSequential

/-- An effect algebra `E` satisfies the *Riesz decomposition property* (`IsRieszEffectAlgebra E`)
if whenever `u ≤ u₁ ⊕ u₂`, there exist `v₁ ≤ u₁` and `v₂ ≤ u₂` with `v₁ ⊕ v₂ = u`. -/
def IsRieszEffectAlgebra (E : Type*) [EffectAlgebra E] : Prop :=
  ∀ ⦃u u₁ u₂ s : E⦄, padd u₁ u₂ = some s → u ≤ s →
    ∃ v₁ v₂ : E, padd v₁ v₂ = some u ∧ v₁ ≤ u₁ ∧ v₂ ≤ u₂

/-- Definitional unfolding of `IsRieszEffectAlgebra`. -/
theorem isRieszEffectAlgebra_def (E : Type*) [EffectAlgebra E] :
    IsRieszEffectAlgebra E ↔
      (∀ ⦃u u₁ u₂ s : E⦄, padd u₁ u₂ = some s → u ≤ s →
        ∃ v₁ v₂ : E, padd v₁ v₂ = some u ∧ v₁ ≤ u₁ ∧ v₂ ≤ u₂) := by
  rfl

/-- An effect algebra `E` is an *MV-effect algebra* (`IsMVEffectAlgebra E`) if its effect algebra
structure is induced via `PaperLib.MVAlgebra.toEffectAlgebra` from a Chang `MVAlgebra` structure
on `E`. -/
def IsMVEffectAlgebra (E : Type*) [inst : EffectAlgebra E] : Prop :=
  ∃ mva : _root_.MVAlgebra E, @MVAlgebra.toEffectAlgebra E mva = inst

/-- Definitional unfolding of `IsMVEffectAlgebra`. -/
theorem isMVEffectAlgebra_def (E : Type*) [inst : EffectAlgebra E] :
    IsMVEffectAlgebra E ↔
      ∃ mva : _root_.MVAlgebra E, @MVAlgebra.toEffectAlgebra E mva = inst := by
  rfl

/-- An effect algebra `E` is *Boolean* (`IsBooleanEffectAlgebra E`) if its effect algebra structure
is induced via `PaperLib.BooleanAlgebra.toEffectAlgebra` from a `BooleanAlgebra` structure
on `E`. -/
def IsBooleanEffectAlgebra (E : Type*) [inst : EffectAlgebra E] : Prop :=
  ∃ ba : _root_.BooleanAlgebra E, @BooleanAlgebra.toEffectAlgebra E ba = inst

/-- Definitional unfolding of `IsBooleanEffectAlgebra`. -/
theorem isBooleanEffectAlgebra_def (E : Type*) [inst : EffectAlgebra E] :
    IsBooleanEffectAlgebra E ↔
      ∃ ba : _root_.BooleanAlgebra E, @BooleanAlgebra.toEffectAlgebra E ba = inst := by
  rfl

/-- A total binary operation `op : E → E → E` on an effect algebra `E` is a *Gudder–Greechie
sequential product* (`IsSequentialProduct op`) if it satisfies `(S1)`–`(S5)`. -/
def IsSequentialProduct {E : Type*} [EffectAlgebra E] (op : E → E → E) : Prop :=
  (∀ a b c d : E, padd b c = some d → padd (op a b) (op a c) = some (op a d)) ∧
  (∀ a : E, op 1 a = a) ∧
  (∀ a b : E, op a b = 0 → op a b = op b a) ∧
  (∀ a b : E, op a b = op b a →
    op a (orthCompl b) = op (orthCompl b) a ∧ ∀ c : E, op a (op b c) = op (op a b) c) ∧
  (∀ a b c : E, op c a = op a c → op c b = op b c →
    op c (op a b) = op (op a b) c ∧
      ∀ d : E, padd a b = some d → op c d = op d c)

/-- Definitional unfolding of `IsSequentialProduct`. -/
theorem isSequentialProduct_def {E : Type*} [EffectAlgebra E] (op : E → E → E) :
    IsSequentialProduct op ↔
      ((∀ a b c d : E, padd b c = some d → padd (op a b) (op a c) = some (op a d)) ∧
       (∀ a : E, op 1 a = a) ∧
       (∀ a b : E, op a b = 0 → op a b = op b a) ∧
       (∀ a b : E, op a b = op b a →
         op a (orthCompl b) = op (orthCompl b) a ∧ ∀ c : E, op a (op b c) = op (op a b) c) ∧
       (∀ a b c : E, op c a = op a c → op c b = op b c →
         op c (op a b) = op (op a b) c ∧
           ∀ d : E, padd a b = some d → op c d = op d c)) := by
  rfl

/-- Every Riesz effect algebra is homogeneous. -/
theorem IsRieszEffectAlgebra.isHomogeneous {E : Type*} [EffectAlgebra E]
    (h : IsRieszEffectAlgebra E) : IsHomogeneous E := by
  rw [isHomogeneous_iff_padd]
  intro u u₁ u₂ s hs hus _
  exact h hs hus

/-- `PaperLib.MVAlgebra.toEffectAlgebra A` is always an MV-effect algebra. -/
theorem isMVEffectAlgebra_toEffectAlgebra (A : Type*) [_root_.MVAlgebra A] :
    @IsMVEffectAlgebra A (MVAlgebra.toEffectAlgebra A) :=
  ⟨‹_root_.MVAlgebra A›, rfl⟩

/-- `PaperLib.BooleanAlgebra.toEffectAlgebra B` is always a Boolean effect algebra. -/
theorem isBooleanEffectAlgebra_toEffectAlgebra (B : Type*) [_root_.BooleanAlgebra B] :
    @IsBooleanEffectAlgebra B (BooleanAlgebra.toEffectAlgebra B) :=
  ⟨‹_root_.BooleanAlgebra B›, rfl⟩

/-- Every MV-effect algebra satisfies the Riesz decomposition property. -/
theorem IsMVEffectAlgebra.isRieszEffectAlgebra {E : Type*} [inst : EffectAlgebra E]
    (h : IsMVEffectAlgebra E) : IsRieszEffectAlgebra E := by
  obtain ⟨mva, rfl⟩ := h
  intro u u₁ u₂ s hs hus
  obtain ⟨_, rfl⟩ := (@MVAlgebra.padd_toEffectAlgebra_eq_some_iff E mva u₁ u₂ s).mp hs
  exact @MVAlgebra.riesz_decomposition_toEffectAlgebra E mva u u₁ u₂ hus

@[instance_reducible]
private def mvOfBooleanAlgebra (B : Type*) [_root_.BooleanAlgebra B] : _root_.MVAlgebra B where
  mvAdd x y := x ⊔ y
  mvNeg x := xᶜ
  mvZero := ⊥
  mvAdd_assoc := sup_assoc
  mvAdd_comm := sup_comm
  mvAdd_zero := sup_bot_eq
  mvNeg_neg := compl_compl
  mvAdd_neg_zero x := by simp
  lukasiewicz x y := by
    have h1 : (xᶜ ⊔ y)ᶜ ⊔ y = x ⊔ y := by
      rw [compl_sup, compl_compl, sup_inf_right, compl_sup_eq_top, inf_top_eq, sup_comm]
    have h2 : (yᶜ ⊔ x)ᶜ ⊔ x = y ⊔ x := by
      rw [compl_sup, compl_compl, sup_inf_right, compl_sup_eq_top, inf_top_eq, sup_comm]
    rw [h1, h2, sup_comm]

/-- Every Boolean effect algebra is an MV-effect algebra. -/
theorem IsBooleanEffectAlgebra.isMVEffectAlgebra {E : Type*} [inst : EffectAlgebra E]
    (h : IsBooleanEffectAlgebra E) : IsMVEffectAlgebra E := by
  obtain ⟨ba, rfl⟩ := h
  refine ⟨@mvOfBooleanAlgebra E ba, ?_⟩
  let _ : _root_.BooleanAlgebra E := ba
  apply EffectAlgebra.ext_inst
  · rfl
  · exact compl_bot
  · intro x y
    apply Option.ext
    intro s
    rw [@MVAlgebra.padd_toEffectAlgebra_eq_some_iff E (mvOfBooleanAlgebra E),
      BooleanAlgebra.padd_toEffectAlgebra_eq_some_iff]
    have hmul : @_root_.MVAlgebra.mvMul E (mvOfBooleanAlgebra E) x y = x ⊓ y := by
      change (xᶜ ⊔ yᶜ)ᶜ = x ⊓ y
      rw [compl_sup, compl_compl, compl_compl]
    have hzero : @_root_.MVAlgebra.mvZero E (mvOfBooleanAlgebra E) = ⊥ := rfl
    have hadd : @_root_.MVAlgebra.mvAdd E (mvOfBooleanAlgebra E) x y = x ⊔ y := rfl
    rw [hmul, hzero, hadd, disjoint_iff]

/-- Every Boolean effect algebra admits a sequential product (given by the Boolean meet). -/
theorem IsBooleanEffectAlgebra.exists_isSequentialProduct {E : Type*} [inst : EffectAlgebra E]
    (h : IsBooleanEffectAlgebra E) : ∃ op : E → E → E, IsSequentialProduct op := by
  obtain ⟨ba, rfl⟩ := h
  let _ : _root_.BooleanAlgebra E := ba
  refine ⟨fun a b ↦ a ⊓ b, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c d hbc
    rw [BooleanAlgebra.padd_toEffectAlgebra_eq_some_iff] at hbc ⊢
    obtain ⟨hdisj, rfl⟩ := hbc
    exact ⟨hdisj.mono inf_le_right inf_le_right, (inf_sup_left a b c).symm⟩
  · exact top_inf_eq
  · intro a b _; exact inf_comm a b
  · intro a b _
    exact ⟨inf_comm a _, fun c ↦ (inf_assoc a b c).symm⟩
  · intro a b c _ _
    refine ⟨inf_comm c (a ⊓ b), fun d _ ↦ ?_⟩
    exact inf_comm c d

/-- Isomorphism invariance of `IsRieszEffectAlgebra`. -/
theorem EffectAlgIso.isRieszEffectAlgebra_iff {E₁ E₂ : Type*} [EffectAlgebra E₁]
    [EffectAlgebra E₂] (e : EffectAlgIso E₁ E₂) :
    IsRieszEffectAlgebra E₁ ↔ IsRieszEffectAlgebra E₂ := by
  constructor
  · intro h u u₁ u₂ s hs hus
    have hs' : padd (e.symm u₁) (e.symm u₂) = some (e.symm s) := e.symm.toHom.map_padd hs
    have hus' : e.symm u ≤ e.symm s := e.symm.toHom.mono hus
    obtain ⟨v₁, v₂, hv, hv₁, hv₂⟩ := h hs' hus'
    refine ⟨e v₁, e v₂, ?_, ?_, ?_⟩
    · simpa using e.toHom.map_padd hv
    · simpa using e.toHom.mono hv₁
    · simpa using e.toHom.mono hv₂
  · intro h u u₁ u₂ s hs hus
    have hs' : padd (e u₁) (e u₂) = some (e s) := e.toHom.map_padd hs
    have hus' : e u ≤ e s := e.toHom.mono hus
    obtain ⟨w₁, w₂, hw, hw₁, hw₂⟩ := h hs' hus'
    refine ⟨e.symm w₁, e.symm w₂, ?_, ?_, ?_⟩
    · simpa using e.symm.toHom.map_padd hw
    · simpa using e.symm.toHom.mono hw₁
    · simpa using e.symm.toHom.mono hw₂

@[instance_reducible]
private def pullMVAlgebra {E₁ E₂ : Type*} (e : E₁ ≃ E₂) (m : _root_.MVAlgebra E₂) :
    _root_.MVAlgebra E₁ where
  mvAdd x y := e.symm (@_root_.MVAlgebra.mvAdd E₂ m (e x) (e y))
  mvNeg x := e.symm (@_root_.MVAlgebra.mvNeg E₂ m (e x))
  mvZero := e.symm (@_root_.MVAlgebra.mvZero E₂ m)
  mvAdd_assoc x y z := by let _ := m; simp [_root_.MVAlgebra.mvAdd_assoc]
  mvAdd_comm x y := by let _ := m; simp [_root_.MVAlgebra.mvAdd_comm]
  mvAdd_zero x := by let _ := m; simp
  mvNeg_neg x := by let _ := m; simp
  mvAdd_neg_zero x := by let _ := m; simp [_root_.MVAlgebra.mvAdd_neg_zero]
  lukasiewicz x y := by let _ := m; simp [_root_.MVAlgebra.lukasiewicz]

private lemma pull_isMVEffectAlgebra {A B : Type*} [iA : EffectAlgebra A] [iB : EffectAlgebra B]
    (f : EffectAlgIso A B) (h : IsMVEffectAlgebra B) : IsMVEffectAlgebra A := by
  obtain ⟨mB, hmB⟩ := h
  let mA : _root_.MVAlgebra A := pullMVAlgebra f.toEquiv mB
  refine ⟨mA, ?_⟩
  apply EffectAlgebra.ext_inst
  · change f.toEquiv.symm (@_root_.MVAlgebra.mvZero B mB) = 0
    have h0 : @_root_.MVAlgebra.mvZero B mB = @Zero.zero B iB.toZero := by rw [← hmB]; rfl
    rw [h0]; exact f.symm.map_zero
  · change f.toEquiv.symm (@_root_.MVAlgebra.mvNeg B mB (f.toEquiv (f.toEquiv.symm
        (@_root_.MVAlgebra.mvZero B mB)))) = 1
    rw [Equiv.apply_symm_apply]
    have h1 : @_root_.MVAlgebra.mvNeg B mB (@_root_.MVAlgebra.mvZero B mB) =
        @One.one B iB.toOne := by
      rw [← hmB]; rfl
    rw [h1]; exact f.symm.map_one
  · intro x y
    apply Option.ext; intro s
    have hpB : ∀ bx by_ bs : B,
        @padd B iB bx by_ = some bs ↔
          @_root_.MVAlgebra.mvMul B mB bx by_ = @_root_.MVAlgebra.mvZero B mB ∧
            @_root_.MVAlgebra.mvAdd B mB bx by_ = bs := by
      intro bx by_ bs; rw [← hmB]
      exact @MVAlgebra.padd_toEffectAlgebra_eq_some_iff B mB bx by_ bs
    rw [@MVAlgebra.padd_toEffectAlgebra_eq_some_iff A mA, ← f.map_padd_eq_some_iff,
      hpB (f x) (f y) (f s)]
    have hneg : ∀ z : A, @_root_.MVAlgebra.mvNeg A mA z =
        f.toEquiv.symm (@_root_.MVAlgebra.mvNeg B mB (f z)) := fun _ ↦ rfl
    have hadd : ∀ z w : A, @_root_.MVAlgebra.mvAdd A mA z w =
        f.toEquiv.symm (@_root_.MVAlgebra.mvAdd B mB (f z) (f w)) := fun _ _ ↦ rfl
    have hmul : @_root_.MVAlgebra.mvMul A mA x y =
        f.toEquiv.symm (@_root_.MVAlgebra.mvMul B mB (f x) (f y)) := by
      have hfs : ∀ b : B, f (f.toEquiv.symm b) = b := f.toEquiv.apply_symm_apply
      rw [@_root_.MVAlgebra.mvMul_def A mA, @_root_.MVAlgebra.mvMul_def B mB,
        hneg, hadd, hneg, hneg]
      simp only [hfs]
    have hzero : @_root_.MVAlgebra.mvZero A mA =
        f.toEquiv.symm (@_root_.MVAlgebra.mvZero B mB) := rfl
    rw [hmul, hzero, hadd x y, f.toEquiv.symm.injective.eq_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩⟩
    · have h3 := congrArg f.toEquiv h2
      rw [Equiv.apply_symm_apply] at h3
      exact h3
    · rw [h2]; exact f.toEquiv.symm_apply_apply s

/-- Isomorphism invariance of `IsMVEffectAlgebra`. -/
theorem EffectAlgIso.isMVEffectAlgebra_iff {E₁ E₂ : Type*} [EffectAlgebra E₁]
    [EffectAlgebra E₂] (e : EffectAlgIso E₁ E₂) :
    IsMVEffectAlgebra E₁ ↔ IsMVEffectAlgebra E₂ :=
  ⟨pull_isMVEffectAlgebra e.symm, pull_isMVEffectAlgebra e⟩

@[instance_reducible]
private def pullBooleanAlgebra {E₁ E₂ : Type*} (e : E₁ ≃ E₂) (ba : _root_.BooleanAlgebra E₂) :
    _root_.BooleanAlgebra E₁ :=
  let _ : _root_.BooleanAlgebra E₂ := ba
  e.booleanAlgebra

private lemma pull_isBooleanEffectAlgebra {A B : Type*} [iA : EffectAlgebra A]
    [iB : EffectAlgebra B] (f : EffectAlgIso A B) (h : IsBooleanEffectAlgebra B) :
    IsBooleanEffectAlgebra A := by
  obtain ⟨baB, hbaB⟩ := h
  let _ : _root_.BooleanAlgebra B := baB
  let baA : _root_.BooleanAlgebra A := pullBooleanAlgebra f.toEquiv baB
  refine ⟨baA, ?_⟩
  apply EffectAlgebra.ext_inst
  · change f.toEquiv.symm ⊥ = 0
    have h0 : (⊥ : B) = @Zero.zero B iB.toZero := by rw [← hbaB]; rfl
    rw [h0]; exact f.symm.map_zero
  · change f.toEquiv.symm ⊤ = 1
    have h1 : (⊤ : B) = @One.one B iB.toOne := by rw [← hbaB]; rfl
    rw [h1]; exact f.symm.map_one
  · intro x y
    apply Option.ext; intro s
    have hpB : ∀ bx by_ bs : B,
        @padd B iB bx by_ = some bs ↔ Disjoint bx by_ ∧ bx ⊔ by_ = bs := by
      intro bx by_ bs; rw [← hbaB]
      exact @BooleanAlgebra.padd_toEffectAlgebra_eq_some_iff B baB bx by_ bs
    rw [@BooleanAlgebra.padd_toEffectAlgebra_eq_some_iff A baA, ← f.map_padd_eq_some_iff,
      hpB (f x) (f y) (f s)]
    have hdisj : @Disjoint A baA.toPartialOrder
        (@_root_.BooleanAlgebra.toBoundedOrder A baA).toOrderBot x y ↔ Disjoint (f x) (f y) := by
      rw [@disjoint_iff A baA.toSemilatticeInf
          (@_root_.BooleanAlgebra.toBoundedOrder A baA).toOrderBot, disjoint_iff]
      change f.toEquiv.symm (f x ⊓ f y) = f.toEquiv.symm ⊥ ↔ f x ⊓ f y = ⊥
      exact f.toEquiv.symm.injective.eq_iff
    have hsup : @Max.max A baA.toMax x y = f.toEquiv.symm (f x ⊔ f y) := rfl
    rw [hdisj, hsup]
    refine ⟨fun ⟨hd, hs⟩ ↦ ⟨hd, ?_⟩, fun ⟨hd, hs⟩ ↦ ⟨hd, ?_⟩⟩
    · have h3 := congrArg f.toEquiv hs
      rw [Equiv.apply_symm_apply] at h3
      exact h3
    · rw [hs]; exact f.toEquiv.symm_apply_apply s

/-- Isomorphism invariance of `IsBooleanEffectAlgebra`. -/
theorem EffectAlgIso.isBooleanEffectAlgebra_iff {E₁ E₂ : Type*} [EffectAlgebra E₁]
    [EffectAlgebra E₂] (e : EffectAlgIso E₁ E₂) :
    IsBooleanEffectAlgebra E₁ ↔ IsBooleanEffectAlgebra E₂ :=
  ⟨pull_isBooleanEffectAlgebra e.symm, pull_isBooleanEffectAlgebra e⟩

end SubclassesAndSequential

/-! ### 2. MV-Effect and Boolean Characterizations of Simplicial Intervals -/

section SimplicialBridges

/-- Every simplicial interval $E_{\mathbf{u}}$ is an MV-effect algebra. -/
@[simp]
theorem isMVEffectAlgebra_simplicialInterval {r : ℕ} (u : Fin r → ℕ) :
    IsMVEffectAlgebra (SimplicialInterval u) := by
  let uZ : Fin r → ℤ := fun i ↦ (u i : ℤ)
  have huZ : Fact ((0 : Fin r → ℤ) ≤ uZ) := ⟨fun i ↦ Int.natCast_nonneg (u i)⟩
  let mIcc : _root_.MVAlgebra (Set.Icc (0 : Fin r → ℤ) uZ) :=
    _root_.MVAlgebra.instMVAlgebraIcc uZ
  let _ : EffectAlgebra (Set.Icc (0 : Fin r → ℤ) uZ) := @MVAlgebra.toEffectAlgebra _ mIcc
  let eZ : SimplicialInterval u ≃ Set.Icc (0 : Fin r → ℤ) uZ :=
    { toFun := fun x ↦ ⟨fun i ↦ (x i : ℤ),
        ⟨fun i ↦ Int.natCast_nonneg _, fun i ↦ Int.ofNat_le.mpr (x.apply_le_bound i)⟩⟩
      invFun := fun z ↦ ⟨fun i ↦ (z.val i).toNat, fun i ↦ Int.toNat_le.mpr (z.property.2 i)⟩
      left_inv := fun x ↦ SimplicialInterval.ext fun i ↦ Int.toNat_natCast (x i)
      right_inv := fun z ↦ Subtype.ext <| funext fun i ↦ Int.toNat_of_nonneg (z.property.1 i) }
  let eIso : EffectAlgIso (SimplicialInterval u) (Set.Icc (0 : Fin r → ℤ) uZ) :=
    { toEquiv := eZ
      map_one' := Subtype.ext <| funext fun i ↦ by
        change ((u i : ℤ) : ℤ) = uZ i - 0
        simp [uZ]
      map_orthogonal_iff' := fun {x y} ↦ by
        rw [@MVAlgebra.orthogonal_toEffectAlgebra_iff _ mIcc,
          SimplicialInterval.orthogonal_iff_forall_add_le]
        constructor
        · intro hmul i
          have hi : ((uZ i - (uZ i - (x i : ℤ) + (uZ i - (y i : ℤ))) ⊓ uZ i) : ℤ) = 0 :=
            congrFun (congrArg Subtype.val hmul) i
          dsimp [uZ] at hi; omega
        · intro hle
          apply Subtype.ext; funext i; have hi := hle i
          change uZ i - (uZ i - (x i : ℤ) + (uZ i - (y i : ℤ))) ⊓ uZ i = 0
          dsimp [uZ]; omega
      map_oadd' := fun {x y} hxy ↦ by
        have hle := SimplicialInterval.orthogonal_iff_forall_add_le.mp hxy
        have hmul : @_root_.MVAlgebra.mvMul _ mIcc (eZ x) (eZ y) =
            @_root_.MVAlgebra.mvZero _ mIcc := by
          apply Subtype.ext; funext i; have hi := hle i
          change uZ i - (uZ i - (x i : ℤ) + (uZ i - (y i : ℤ))) ⊓ uZ i = 0
          dsimp [uZ]; omega
        have hpadd : @padd _ (@MVAlgebra.toEffectAlgebra _ mIcc) (eZ x) (eZ y) =
            some (@_root_.MVAlgebra.mvAdd _ mIcc (eZ x) (eZ y)) :=
          (@MVAlgebra.padd_toEffectAlgebra_eq_some_iff _ mIcc _ _ _).mpr ⟨hmul, rfl⟩
        have hoadd := @oadd_eq_of_padd_eq_some _ (@MVAlgebra.toEffectAlgebra _ mIcc) _ _ _ hpadd
        change eZ (oadd x y) = oadd (eZ x) (eZ y)
        rw [hoadd]
        apply Subtype.ext; funext i
        have hi := hle i
        have hadd_i := SimplicialInterval.oadd_apply_of_orthogonal hxy i
        change ((oadd x y) i : ℤ) = ((x i : ℤ) + (y i : ℤ)) ⊓ uZ i
        rw [hadd_i]; dsimp [uZ]; omega }
  exact (@EffectAlgIso.isMVEffectAlgebra_iff _ _ _ (@MVAlgebra.toEffectAlgebra _ mIcc) eIso).mpr
    (isMVEffectAlgebra_toEffectAlgebra _)

/-- Every finite chain `Chain n` is an MV-effect algebra. -/
@[simp]
theorem isMVEffectAlgebra_chain (n : ℕ) : IsMVEffectAlgebra (Chain n) :=
  (simplicialIntervalSingletonIso n).isMVEffectAlgebra_iff.mp
    (isMVEffectAlgebra_simplicialInterval ![n])

/-- `SimplicialInterval u` is a Boolean effect algebra if and only if `u i ≤ 1` for every `i`. -/
theorem isBooleanEffectAlgebra_simplicialInterval_iff {r : ℕ} (u : Fin r → ℕ) :
    IsBooleanEffectAlgebra (SimplicialInterval u) ↔ ∀ i : Fin r, u i ≤ 1 := by
  constructor
  · rintro ⟨ba, hba⟩ i
    by_contra hgt
    have hu2 : 2 ≤ u i := by omega
    let e : SimplicialInterval u :=
      ⟨Pi.single i 1, fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp; omega
        · simp [hj]⟩
    have horth : Orthogonal e e := by
      rw [SimplicialInterval.orthogonal_iff_forall_add_le]
      intro j
      by_cases hj : j = i
      · subst hj; simpa [e] using hu2
      · simp [e, hj]
    have hsharp : IsSharp e := by
      rw [← hba]
      exact @BooleanAlgebra.isSharp_toEffectAlgebra (SimplicialInterval u) ba e
    have he_le : e ≤ orthCompl e := orthogonal_iff_le_orthCompl.mp horth
    have he0 : e = 0 := isSharp_iff.mp hsharp e le_rfl he_le
    have h10 := congrArg (fun x : SimplicialInterval u ↦ x i) he0
    simp [e] at h10
  · intro hu1
    let S := {i : Fin r // u i = 1}
    let _ : EffectAlgebra (S → Bool) := BooleanAlgebra.toEffectAlgebra (S → Bool)
    let eBool : EffectAlgIso (SimplicialInterval u) (S → Bool) :=
      { toEquiv :=
          { toFun := fun x j ↦ decide (x j.val = 1)
            invFun := fun b ↦
              ⟨fun i ↦ if h : u i = 1 then (if b ⟨i, h⟩ then 1 else 0) else 0,
               fun i ↦ by
                 by_cases h : u i = 1
                 · simp only [h, ↓reduceDIte]; split_ifs <;> omega
                 · simp [h]⟩
            left_inv := fun x ↦ SimplicialInterval.ext fun i ↦ by
              have hiu := hu1 i
              have hxi := x.apply_le_bound i
              by_cases h : u i = 1
              · simp only [SimplicialInterval.coe_mk, h, ↓reduceDIte]
                rcases (by omega : x i = 0 ∨ x i = 1) with hx0 | hx1
                · simp [hx0]
                · simp [hx1]
              · have hx0 : x i = 0 := by omega
                simp [h, hx0]
            right_inv := fun b ↦ funext fun ⟨i, hi⟩ ↦ by
              cases hb : b ⟨i, hi⟩ <;> simp [hi, hb] }
        map_one' := funext fun ⟨i, hi⟩ ↦ by
          change decide ((1 : SimplicialInterval u) i = 1) = true
          simp [hi]
        map_orthogonal_iff' := fun {x y} ↦ by
          rw [BooleanAlgebra.orthogonal_toEffectAlgebra_iff,
            SimplicialInterval.orthogonal_iff_forall_add_le, Pi.disjoint_iff]
          constructor
          · intro hdisj i
            have hiu := hu1 i; have hxi := x.apply_le_bound i; have hyi := y.apply_le_bound i
            by_cases hi : u i = 1
            · have hd := hdisj ⟨i, hi⟩
              rw [disjoint_iff] at hd
              change (decide (x i = 1) && decide (y i = 1)) = false at hd
              by_cases hx1 : x i = 1 <;> by_cases hy1 : y i = 1
              · simp [hx1, hy1] at hd
              · omega
              · omega
              · omega
            · omega
          · intro hle ⟨i, hi⟩
            have hxy := hle i
            rw [disjoint_iff]
            change (decide (x i = 1) && decide (y i = 1)) = false
            by_cases hx1 : x i = 1 <;> by_cases hy1 : y i = 1 <;>
              [omega; simp [hy1]; simp [hx1]; simp [hx1]]
        map_oadd' := fun {x y} hxy ↦ by
          have hle := SimplicialInterval.orthogonal_iff_forall_add_le.mp hxy
          have hdisj : Disjoint (fun j : S ↦ decide (x j.val = 1))
              (fun j : S ↦ decide (y j.val = 1)) := by
            rw [Pi.disjoint_iff]
            rintro ⟨i, hi⟩
            have := hle i
            rw [disjoint_iff]
            change (decide (x i = 1) && decide (y i = 1)) = false
            by_cases hx1 : x i = 1 <;> by_cases hy1 : y i = 1 <;>
              [omega; simp [hy1]; simp [hx1]; simp [hx1]]
          have hpadd := (@BooleanAlgebra.padd_toEffectAlgebra_eq_some_iff (S → Bool) _ _ _ _).mpr
            ⟨hdisj, rfl⟩
          have hoadd := @oadd_eq_of_padd_eq_some (S → Bool)
            (BooleanAlgebra.toEffectAlgebra (S → Bool)) _ _ _ hpadd
          change (fun j : S ↦ decide ((oadd x y) j.val = 1)) =
            oadd (fun j : S ↦ decide (x j.val = 1)) (fun j : S ↦ decide (y j.val = 1))
          rw [hoadd]
          funext ⟨i, hi⟩
          have hadd_i := SimplicialInterval.oadd_apply_of_orthogonal hxy i
          have hxy_i := hle i
          change decide ((oadd x y) i = 1) = (decide (x i = 1) || decide (y i = 1))
          rw [hadd_i]
          have hxi := x.apply_le_bound i; have hyi := y.apply_le_bound i
          rcases (by omega : x i = 0 ∨ x i = 1) with hx0 | hx1 <;>
          rcases (by omega : y i = 0 ∨ y i = 1) with hy0 | hy1 <;>
          [simp [hx0, hy0]; simp [hx0, hy1]; simp [hx1, hy0]; omega] }
    exact (@EffectAlgIso.isBooleanEffectAlgebra_iff _ _ _
      (BooleanAlgebra.toEffectAlgebra (S → Bool)) eBool).mpr
      (isBooleanEffectAlgebra_toEffectAlgebra (S → Bool))

end SimplicialBridges

/-! ### 3. Simplicial Coordinatization of Finite Riesz and MV-Effect Algebras -/

section SimplicialCoordinatization

private def finOptSum {E : Type*} [EffectAlgebra E] : ∀ {r : ℕ}, (Fin r → Option E) → Option E
  | 0, _ => some 0
  | _ + 1, f => optPadd (f 0) (finOptSum fun i ↦ f i.succ)

private lemma finOptSum_some_zero {E : Type*} [EffectAlgebra E] :
    ∀ {r : ℕ}, finOptSum (fun _ : Fin r ↦ some (0 : E)) = some 0
  | 0 => rfl
  | _ + 1 => by simp [finOptSum, finOptSum_some_zero]

private lemma finOptSum_optPadd {E : Type*} [EffectAlgebra E] :
    ∀ {r : ℕ} (f g : Fin r → Option E),
      finOptSum (fun i ↦ optPadd (f i) (g i)) = optPadd (finOptSum f) (finOptSum g)
  | 0, _, _ => (some_zero_optPadd (some 0)).symm
  | _ + 1, f, g => by
    simp only [finOptSum, finOptSum_optPadd]
    rw [optPadd_assoc, ← optPadd_assoc (g 0), optPadd_comm (g 0), optPadd_assoc, ← optPadd_assoc]

private def evalAtomVec {E : Type*} [EffectAlgebra E] {r : ℕ} (a : Fin r → E)
    (x : Fin r → ℕ) : Option E :=
  finOptSum fun i ↦ paddNSMul (x i) (a i)

private lemma evalAtomVec_zero {E : Type*} [EffectAlgebra E] {r : ℕ} (a : Fin r → E) :
    evalAtomVec a 0 = some 0 := by
  simpa [evalAtomVec] using finOptSum_some_zero

private lemma evalAtomVec_add {E : Type*} [EffectAlgebra E] {r : ℕ} (a : Fin r → E)
    (x y : Fin r → ℕ) :
    evalAtomVec a (x + y) = optPadd (evalAtomVec a x) (evalAtomVec a y) := by
  simp only [evalAtomVec, Pi.add_apply, paddNSMul_add]
  exact finOptSum_optPadd _ _

private lemma evalAtomVec_single {E : Type*} [EffectAlgebra E] :
    ∀ {r : ℕ} (a : Fin r → E) (j : Fin r) (k : ℕ),
      evalAtomVec a (Pi.single j k) = paddNSMul k (a j)
  | 0, _, j, _ => j.elim0
  | r + 1, a, j, k => by
    refine Fin.cases ?_ ?_ j
    · simp [evalAtomVec, finOptSum, finOptSum_some_zero]
    · intro j'
      have htail : (fun i : Fin r ↦ (Pi.single j'.succ k : Fin (r + 1) → ℕ) i.succ) =
          Pi.single j' k := by
        funext i
        by_cases hi : i = j'
        · subst hi; simp
        · simp [hi, Fin.succ_inj]
      simp only [evalAtomVec, finOptSum, Pi.single_eq_of_ne (Fin.succ_ne_zero j').symm,
        paddNSMul_zero, some_zero_optPadd]
      change evalAtomVec (fun i : Fin r ↦ a i.succ)
        (fun i : Fin r ↦ (Pi.single j'.succ k : Fin (r + 1) → ℕ) i.succ) = paddNSMul k (a j'.succ)
      rw [htail]
      exact evalAtomVec_single (fun i ↦ a i.succ) j' k

private lemma riesz_atom_le_or {E : Type*} [EffectAlgebra E] (hR : IsRieszEffectAlgebra E)
    {p y₁ y₂ s : E} (hp : IsEffectAtom p) (hy : padd y₁ y₂ = some s) (hps : p ≤ s) :
    p ≤ y₁ ∨ p ≤ y₂ := by
  obtain ⟨v₁, v₂, hv, hv₁, hv₂⟩ := hR hy hps
  rcases (isEffectAtom_iff.mp hp).2 v₁ (le_of_padd_eq_some hv) with rfl | rfl
  · rw [zero_padd, Option.some.injEq] at hv
    exact Or.inr (hv ▸ hv₂)
  · exact Or.inl hv₁

private lemma riesz_atom_not_le_paddNSMul_of_ne {E : Type*} [EffectAlgebra E]
    (hR : IsRieszEffectAlgebra E) {p q : E} (hp : IsEffectAtom p) (hq : IsEffectAtom q)
    (hpq : p ≠ q) : ∀ {k : ℕ} {y : E}, paddNSMul k q = some y → ¬ p ≤ y
  | 0, y, hy, hpy => by
    simp only [paddNSMul_zero, Option.some.injEq] at hy
    subst hy
    exact (isEffectAtom_iff.mp hp).1 (le_zero_iff.mp hpy)
  | k + 1, y, hy, hpy => by
    rw [paddNSMul_succ] at hy
    rcases hk : paddNSMul k q with _ | z
    · rw [hk] at hy; cases hy
    · rw [hk, Option.bind_some] at hy
      rcases riesz_atom_le_or hR hp hy hpy with hpz | hpq_le
      · exact riesz_atom_not_le_paddNSMul_of_ne hR hp hq hpq hk hpz
      · rcases (isEffectAtom_iff.mp hq).2 p hpq_le with rfl | rfl
        · exact (isEffectAtom_iff.mp hp).1 rfl
        · exact hpq rfl

private lemma riesz_pos_of_atom_le_evalAtomVec {E : Type*} [EffectAlgebra E]
    (hR : IsRieszEffectAlgebra E) {r : ℕ} :
    ∀ {a : Fin r → E} (_ : ∀ i, IsEffectAtom (a i))
      (_ : Function.Injective a) {x : Fin r → ℕ} {s : E} (j : Fin r),
      evalAtomVec a x = some s → a j ≤ s → 1 ≤ x j := by
  induction r with
  | zero => intro _ _ _ _ _ j _ _; exact j.elim0
  | succ r ih =>
    intro a ha_atom ha_inj x s j hx haj
    simp only [evalAtomVec, finOptSum] at hx
    rcases h0 : paddNSMul (x 0) (a 0) with _ | s₀
    · rw [h0] at hx; cases hx
    · rcases htail : finOptSum (fun i : Fin r ↦ paddNSMul (x i.succ) (a i.succ)) with _ | s₁
      · rw [h0, htail] at hx; cases hx
      · rw [h0, htail, optPadd_some] at hx
        rcases riesz_atom_le_or hR (ha_atom j) hx haj with hs₀ | hs₁
        · refine Fin.cases ?_ ?_ j hs₀
          · intro ha0
            by_cases hx0 : x 0 = 0
            · rw [hx0, paddNSMul_zero, Option.some.injEq] at h0
              subst h0
              exact absurd (le_zero_iff.mp ha0) (isEffectAtom_iff.mp (ha_atom 0)).1
            · omega
          · intro j' haj'
            exact absurd haj' (riesz_atom_not_le_paddNSMul_of_ne hR (ha_atom j'.succ) (ha_atom 0)
              (fun heq ↦ Fin.succ_ne_zero j' (ha_inj heq)) h0)
        · refine Fin.cases ?_ ?_ j hs₁
          · intro ha0
            exfalso
            have hcontra : ∀ {m : ℕ} {b : Fin m → E}, (∀ i, IsEffectAtom (b i)) →
                (∀ i, a 0 ≠ b i) → ∀ {w : Fin m → ℕ} {t : E},
                evalAtomVec b w = some t → ¬ a 0 ≤ t := by
              intro m
              induction m with
              | zero =>
                intro b _ _ w t ht hle
                have ht0 : t = 0 := by simpa [evalAtomVec, finOptSum] using ht.symm
                subst ht0
                exact (isEffectAtom_iff.mp (ha_atom 0)).1 (le_zero_iff.mp hle)
              | succ m ihm =>
                intro b hb hne w t ht hle
                simp only [evalAtomVec, finOptSum] at ht
                rcases hw0 : paddNSMul (w 0) (b 0) with _ | t₀
                · rw [hw0] at ht; cases ht
                · rcases hwt : finOptSum (fun i : Fin m ↦ paddNSMul (w i.succ) (b i.succ))
                      with _ | t₁
                  · rw [hw0, hwt] at ht; cases ht
                  · rw [hw0, hwt, optPadd_some] at ht
                    rcases riesz_atom_le_or hR (ha_atom 0) ht hle with ht₀ | ht₁
                    · exact riesz_atom_not_le_paddNSMul_of_ne hR (ha_atom 0) (hb 0) (hne 0)
                        hw0 ht₀
                    · exact ihm (fun i ↦ hb i.succ) (fun i ↦ hne i.succ) hwt ht₁
            exact hcontra (fun i ↦ ha_atom i.succ)
              (fun i heq ↦ Fin.succ_ne_zero i (ha_inj heq.symm)) htail ha0
          · intro j' haj'
            exact ih (fun i ↦ ha_atom i.succ)
              (fun _ _ h ↦ Fin.succ_inj.mp (ha_inj h)) j' htail haj'

private lemma evalAtomVec_exists_of_finite {E : Type*} [EffectAlgebra E] [Finite E]
    {r : ℕ} {a : Fin r → E}
    (ha_surj : ∀ p : E, IsEffectAtom p → ∃ j : Fin r, a j = p) (z : E) :
    ∃ x : Fin r → ℕ, evalAtomVec a x = some z := by
  classical
  refine WellFounded.induction (C := fun y ↦ ∃ x : Fin r → ℕ, evalAtomVec a x = some y)
    (Finite.wellFounded_of_trans_of_irrefl (· < ·)) z ?_
  intro y ih
  by_cases hy0 : y = 0
  · subst hy0; exact ⟨0, evalAtomVec_zero a⟩
  · obtain ⟨p, hp_atom, hpy⟩ := isEffectAtomic_of_finite y hy0
    obtain ⟨j, rfl⟩ := ha_surj p hp_atom
    obtain ⟨y', hy'⟩ := exists_padd_of_le hpy
    have hlt : y' < y := by
      refine lt_of_le_of_ne (le_of_padd_eq_some (padd_comm (a j) y' ▸ hy')) ?_
      intro heq
      subst heq
      exact (isEffectAtom_iff.mp hp_atom).1 (eq_of_padd_eq_right hy' (zero_padd y'))
    obtain ⟨x', hx'⟩ := ih y' hlt
    refine ⟨x' + Pi.single j 1, ?_⟩
    rw [evalAtomVec_add, hx', evalAtomVec_single, paddNSMul_one, optPadd_some, padd_comm]
    exact hy'

private lemma evalAtomVec_inj {E : Type*} [EffectAlgebra E] (hR : IsRieszEffectAlgebra E)
    {r : ℕ} {a : Fin r → E} (ha_atom : ∀ i, IsEffectAtom (a i)) (ha_inj : Function.Injective a) :
    ∀ (n : ℕ) {x y : Fin r → ℕ} {z : E}, ∑ i, x i = n →
      evalAtomVec a x = some z → evalAtomVec a y = some z → x = y
  | 0, x, y, z, hsum, hx, hy => by
    have hx0 : x = 0 := by
      funext i
      exact Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_univ i)
    subst hx0
    rw [evalAtomVec_zero, Option.some.injEq] at hx
    subst hx
    funext j
    change 0 = y j
    by_contra hyj
    have hpos : 1 ≤ y j := Nat.pos_of_ne_zero (Ne.symm hyj)
    have hsplit : y = (y - Pi.single j 1) + Pi.single j 1 := by
      funext i
      by_cases hij : i = j
      · subst hij; simp; omega
      · simp [hij]
    rw [hsplit, evalAtomVec_add, evalAtomVec_single, paddNSMul_one] at hy
    rcases hrem : evalAtomVec a (y - Pi.single j 1) with _ | w
    · rw [hrem] at hy; simp at hy
    · rw [hrem, optPadd_some] at hy
      have haj0 : a j ≤ 0 := le_of_padd_eq_some (padd_comm w (a j) ▸ hy)
      exact (isEffectAtom_iff.mp (ha_atom j)).1 (le_zero_iff.mp haj0)
  | n + 1, x, y, z, hsum, hx, hy => by
    classical
    have hex : ∃ j : Fin r, 1 ≤ x j := by
      by_contra hall
      push Not at hall
      have hx0 : ∀ i : Fin r, x i = 0 := fun i ↦ by have := hall i; omega
      simp [hx0] at hsum
    obtain ⟨j, hj⟩ := hex
    let x' : Fin r → ℕ := x - Pi.single j 1
    have hx_split : x = x' + Pi.single j 1 := by
      funext i
      change x i = (x - Pi.single j 1 : Fin r → ℕ) i + (Pi.single j 1 : Fin r → ℕ) i
      by_cases hij : i = j
      · subst hij; simp only [Pi.sub_apply, Pi.single_eq_same]; omega
      · simp [hij]
    have hx_eq : optPadd (evalAtomVec a x') (some (a j)) = some z := by
      have htmp := hx
      rw [hx_split, evalAtomVec_add, evalAtomVec_single, paddNSMul_one] at htmp
      exact htmp
    rcases hx' : evalAtomVec a x' with _ | zx
    · rw [hx'] at hx_eq; simp at hx_eq
    · rw [hx', optPadd_some] at hx_eq
      have haj_z : a j ≤ z := le_of_padd_eq_some (padd_comm zx (a j) ▸ hx_eq)
      have hyj : 1 ≤ y j := riesz_pos_of_atom_le_evalAtomVec hR ha_atom ha_inj j hy haj_z
      let y' : Fin r → ℕ := y - Pi.single j 1
      have hy_split : y = y' + Pi.single j 1 := by
        funext i
        change y i = (y - Pi.single j 1 : Fin r → ℕ) i + (Pi.single j 1 : Fin r → ℕ) i
        by_cases hij : i = j
        · subst hij; simp only [Pi.sub_apply, Pi.single_eq_same]; omega
        · simp [hij]
      have hy_eq : optPadd (evalAtomVec a y') (some (a j)) = some z := by
        have htmp := hy
        rw [hy_split, evalAtomVec_add, evalAtomVec_single, paddNSMul_one] at htmp
        exact htmp
      rcases hy' : evalAtomVec a y' with _ | zy
      · rw [hy'] at hy_eq; simp at hy_eq
      · rw [hy', optPadd_some] at hy_eq
        have hzx_zy : zx = zy := eq_of_padd_eq_right hx_eq hy_eq
        subst hzx_zy
        have hsum' : ∑ i, x' i = n := by
          have h1 : ∑ i, x i = ∑ i, x' i + ∑ i, (Pi.single j 1 : Fin r → ℕ) i := by
            rw [← Finset.sum_add_distrib]
            exact congrArg (Finset.sum Finset.univ) hx_split
          have hsingle : ∑ i : Fin r, (Pi.single j 1 : Fin r → ℕ) i = 1 := by
            rw [Finset.sum_eq_single j (fun b _ hb ↦ Pi.single_eq_of_ne hb 1)
              (fun h ↦ absurd (Finset.mem_univ j) h), Pi.single_eq_same]
          omega
        have hxy' : x' = y' := evalAtomVec_inj hR ha_atom ha_inj n hsum' hx' hy'
        rw [hx_split, hy_split, hxy']

/-- **Simplicial coordinatization of finite Riesz effect algebras** (Foulis–Bennett 1994;
Jenčová–Pulmannová 2008): every finite effect algebra satisfying the Riesz decomposition property
is isomorphic to `SimplicialInterval u` for a positive bound vector `u : Fin r → ℕ`. -/
theorem exists_simplicialInterval_iso_of_isRieszEffectAlgebra {E : Type*} [EffectAlgebra E]
    [Finite E] (hR : IsRieszEffectAlgebra E) :
    ∃ (r : ℕ) (u : Fin r → ℕ), (∀ i : Fin r, 0 < u i) ∧
      Nonempty (EffectAlgIso E (SimplicialInterval u)) := by
  classical
  let AtomSub := {p : E // IsEffectAtom p}
  have : Fintype E := Fintype.ofFinite E
  let eAtom : Fin (Fintype.card AtomSub) ≃ AtomSub := (Fintype.equivFin AtomSub).symm
  let r : ℕ := Fintype.card AtomSub
  let a : Fin r → E := fun i ↦ (eAtom i).val
  have ha_atom : ∀ i : Fin r, IsEffectAtom (a i) := fun i ↦ (eAtom i).property
  have ha_inj : Function.Injective a := fun i j hij ↦ eAtom.injective (Subtype.ext hij)
  have ha_surj : ∀ p : E, IsEffectAtom p → ∃ j : Fin r, a j = p :=
    fun p hp ↦ ⟨eAtom.symm ⟨p, hp⟩, congrArg Subtype.val (eAtom.apply_symm_apply ⟨p, hp⟩)⟩
  let u : Fin r → ℕ := fun i ↦ natIsotropicIndex (a i)
  have hu_pos : ∀ i : Fin r, 0 < u i :=
    fun i ↦ one_le_natIsotropicIndex (isEffectAtom_iff.mp (ha_atom i)).1
  have hle_u_of_some : ∀ {x : Fin r → ℕ} {z : E}, evalAtomVec a x = some z →
      ∀ j : Fin r, x j ≤ u j := by
    intro x z hx j
    have hsplit : x = Pi.single j (x j) + (x - Pi.single j (x j)) := by
      funext i
      by_cases hij : i = j
      · subst hij; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Nat.sub_self,
          Nat.add_zero]
      · simp [hij]
    rw [hsplit, evalAtomVec_add, evalAtomVec_single] at hx
    rcases hxj : paddNSMul (x j) (a j) with _ | sj
    · rw [hxj] at hx; simp at hx
    · have hle : (x j : ℕ∞) ≤ isotropicIndex (a j) := coe_le_isotropicIndex (by simp [hxj])
      rw [← coe_natIsotropicIndex (isEffectAtom_iff.mp (ha_atom j)).1] at hle
      exact ENat.natCast_le_natCast.mp hle
  obtain ⟨w, hw⟩ := evalAtomVec_exists_of_finite ha_surj (1 : E)
  have hwu : w = u := by
    funext j
    have hw_le : w j ≤ u j := hle_u_of_some hw j
    by_contra hne
    have hlt : w j < u j := lt_of_le_of_ne hw_le hne
    let w_rest : Fin r → ℕ := w - Pi.single j (w j)
    have hw_split : w = Pi.single j (w j) + w_rest := by
      funext i
      change w i = (Pi.single j (w j) : Fin r → ℕ) i + (w - Pi.single j (w j) : Fin r → ℕ) i
      by_cases hij : i = j
      · subst hij; simp only [Pi.sub_apply, Pi.single_eq_same, Nat.sub_self, Nat.add_zero]
      · simp [hij]
    have hw_eq : optPadd (paddNSMul (w j) (a j)) (evalAtomVec a w_rest) = some 1 := by
      have htmp := hw
      rw [hw_split, evalAtomVec_add, evalAtomVec_single] at htmp
      exact htmp
    rcases h1 : paddNSMul (w j) (a j) with _ | sj
    · rw [h1] at hw_eq; simp at hw_eq
    · rcases h2 : evalAtomVec a w_rest with _ | srest
      · rw [h1, h2] at hw_eq; simp at hw_eq
      · rw [h1, h2, optPadd_some] at hw_eq
        have hsrest : srest = orthCompl sj := eq_orthCompl_of_padd_eq_one hw_eq
        have hsucc_some : (paddNSMul (w j + 1) (a j)).isSome :=
          paddNSMul_isSome_of_le
            (paddNSMul_natIsotropicIndex_isSome (isEffectAtom_iff.mp (ha_atom j)).1) hlt
        rw [paddNSMul_succ, h1, Option.bind_some] at hsucc_some
        have horth : Orthogonal (a j) sj := (orthogonal_iff_exists.mpr
          (Option.isSome_iff_exists.mp hsucc_some)).symm
        have haj_le : a j ≤ srest := hsrest ▸ orthogonal_iff_le_orthCompl.mp horth
        have hpos : 1 ≤ w_rest j :=
          riesz_pos_of_atom_le_evalAtomVec hR ha_atom ha_inj j h2 haj_le
        have hrest0 : w_rest j = 0 := by simp [w_rest]
        omega
  subst hwu
  have hsome_of_mem : ∀ x : SimplicialInterval u, (evalAtomVec a x).isSome := by
    intro x
    have hsplit : u = (x : Fin r → ℕ) + (u - x) :=
      funext fun i ↦ (Nat.add_sub_of_le (x.le_bound i)).symm
    have heq := hw
    rw [hsplit, evalAtomVec_add] at heq
    rcases hx : evalAtomVec a x with _ | sx
    · rw [hx] at heq; simp at heq
    · rfl
  let phi : SimplicialInterval u → E := fun x ↦ (evalAtomVec a x).get (hsome_of_mem x)
  have hphi_spec : ∀ x : SimplicialInterval u, evalAtomVec a x = some (phi x) :=
    fun x ↦ (Option.some_get (hsome_of_mem x)).symm
  have hphi_bij : Function.Bijective phi := by
    refine ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
    · have hfn := evalAtomVec_inj hR ha_atom ha_inj (∑ i, x i) rfl
        (hphi_spec x) (hxy ▸ hphi_spec y)
      exact SimplicialInterval.ext fun i ↦ congrFun hfn i
    · obtain ⟨x, hx⟩ := evalAtomVec_exists_of_finite ha_surj z
      refine ⟨⟨x, hle_u_of_some hx⟩, ?_⟩
      exact Option.some.inj ((hphi_spec ⟨x, hle_u_of_some hx⟩).symm.trans hx)
  let isoInv : EffectAlgIso (SimplicialInterval u) E :=
    { toEquiv := Equiv.ofBijective phi hphi_bij
      map_one' := Option.some.inj ((hphi_spec 1).symm.trans hw)
      map_orthogonal_iff' := fun {x y} ↦ by
        rw [SimplicialInterval.orthogonal_iff_forall_add_le, orthogonal_iff_exists]
        constructor
        · rintro ⟨s, hs⟩
          have hsum : evalAtomVec a ((x : Fin r → ℕ) + y) = some s := by
            rw [evalAtomVec_add, hphi_spec x, hphi_spec y, optPadd_some]
            exact hs
          exact hle_u_of_some hsum
        · intro hle
          refine ⟨phi ⟨(x : Fin r → ℕ) + y, hle⟩, ?_⟩
          have hsum := hphi_spec ⟨(x : Fin r → ℕ) + y, hle⟩
          change evalAtomVec a ((x : Fin r → ℕ) + y) = _ at hsum
          rw [evalAtomVec_add, hphi_spec x, hphi_spec y, optPadd_some] at hsum
          exact hsum
      map_oadd' := fun {x y} hxy ↦ by
        have hle := SimplicialInterval.orthogonal_iff_forall_add_le.mp hxy
        have hoadd_eq : oadd x y = ⟨(x : Fin r → ℕ) + y, hle⟩ :=
          SimplicialInterval.ext fun i ↦ SimplicialInterval.oadd_apply_of_orthogonal hxy i
        have hsum := hphi_spec ⟨(x : Fin r → ℕ) + y, hle⟩
        change evalAtomVec a ((x : Fin r → ℕ) + y) = _ at hsum
        rw [evalAtomVec_add, hphi_spec x, hphi_spec y, optPadd_some] at hsum
        change phi (oadd x y) = oadd (phi x) (phi y)
        rw [hoadd_eq]
        exact (oadd_eq_of_padd_eq_some hsum).symm }
  exact ⟨r, u, hu_pos, ⟨isoInv.symm⟩⟩

/-- **Simplicial coordinatization of finite MV-effect algebras** (Jenčová–Pulmannová 2008): every
finite MV-effect algebra `E` is isomorphic to `SimplicialInterval u` for some `r : ℕ` and
`u : Fin r → ℕ` with `∀ i, 0 < u i`. -/
theorem exists_simplicialInterval_iso_of_isMVEffectAlgebra {E : Type*} [EffectAlgebra E]
    [Finite E] (hMV : IsMVEffectAlgebra E) :
    ∃ (r : ℕ) (u : Fin r → ℕ), (∀ i : Fin r, 0 < u i) ∧
      Nonempty (EffectAlgIso E (SimplicialInterval u)) :=
  exists_simplicialInterval_iso_of_isRieszEffectAlgebra hMV.isRieszEffectAlgebra

/-- On finite effect algebras, being an MV-effect algebra is equivalent to satisfying the Riesz
decomposition property. -/
theorem isMVEffectAlgebra_iff_isRieszEffectAlgebra {E : Type*} [EffectAlgebra E] [Finite E] :
    IsMVEffectAlgebra E ↔ IsRieszEffectAlgebra E := by
  refine ⟨IsMVEffectAlgebra.isRieszEffectAlgebra, fun hR ↦ ?_⟩
  obtain ⟨_, u, _, ⟨e⟩⟩ := exists_simplicialInterval_iso_of_isRieszEffectAlgebra hR
  exact e.isMVEffectAlgebra_iff.mpr (isMVEffectAlgebra_simplicialInterval u)

end SimplicialCoordinatization

end EffectAlgebra

end PaperLib
