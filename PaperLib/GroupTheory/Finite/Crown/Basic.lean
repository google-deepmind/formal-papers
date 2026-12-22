module

public import PaperLib.GroupTheory.Subgroup.ChiefSeries
public import Mathlib.GroupTheory.Frattini
public import Mathlib.RingTheory.LittleWedderburn
public import TauCeti.GroupTheory.Complement.CrossedProjection

import PaperLib.GroupTheory.Finite.Fitting
import PaperLib.GroupTheory.Finite.Gaschutz.FrattiniSplitting

/-!
# Irreducible $G$-Modules, Complement Derivations, and Gaschütz Crowns

Irreducible additive $G$-modules, Schur–Wedderburn endomorphism fields $\mathrm{End}_G(V)$,
derivation vector-space counting for complements of abelian minimal normal subgroups, Gaschütz
crown kernels $R_G(V)$ and $V$-ranks $\delta_G(V)$, generation across crown kernels, and split
crowns in Frattini-free finite solvable groups.

## Main declarations

- `Group.gEndSubring`, `Group.GEnd`, `Group.IsGModuleIso`, `Group.IsIrreducibleGModule`,
  `PaperLib.Subgroup.IsMinimalNormal.isIrreducibleGModule`,
  `Group.IsIrreducibleGModule.gEndDivisionRing`, `.gEndField`, `.natCard_eq_pow_finrank`,
  `.prime_dvd_natCard_gEnd`, `.finrank_eq_one_and_natCard_gEnd_eq_of_comm`,
  `.prime_natCard_and_gEnd_eq_of_trivial`.
- `Subgroup.derivationSubmodule`, `Subgroup.complementsContainingEquivDerivation`,
  `Subgroup.natCard_complements_eq_pow_finrank`,
  `Subgroup.natCard_complements_mul_gEnd_le_of_lt_pow`.
- `Subgroup.normalSectionConjAction`, `Subgroup.normalSectionEquivMap`,
  `Group.moduleCentralizer`, `Subgroup.IsComplementedChiefFactor`, `Group.crownGenerators`,
  `Group.crownKernel`, `Group.crownRank`, `Subgroup.inf_moduleCentralizer_mem_crownGenerators`,
  `Subgroup.crownKernel_le_of_isComplement'`, `Group.crownKernel_isGModuleIso_pi_and_complemented`,
  `Group.crownKernel_le_of_isGModuleIso_pi_of_complemented`,
  `Subgroup.eq_top_of_forall_sup_crownKernel_eq_top`, `Group.exists_split_crown_of_frattini_eq_bot`,
  `Subgroup.eq_top_of_sup_crownKernel_and_sup_splitCrown_eq_top`, and $S_3$/`ZMod 4` witnesses.
-/

@[expose] public section

open scoped IsMulCommutative commutatorElement Pointwise

/-! ### Irreducible $G$-modules, $G$-endomorphism rings, and Schur–Wedderburn -/

/-- The subring of $G$-equivariant additive endomorphisms inside `AddMonoid.End V`. -/
def Group.gEndSubring (G V : Type*) [Group G] [AddCommGroup V] [DistribMulAction G V] :
    Subring (AddMonoid.End V) where
  carrier := {f : AddMonoid.End V | ∀ (g : G) (v : V), f (g • v) = g • f v}
  mul_mem' {f₁ f₂} h₁ h₂ g v := by change f₁ (f₂ (g • v)) = g • f₁ (f₂ v); rw [h₂, h₁]
  one_mem' _ _ := rfl
  add_mem' {f₁ f₂} h₁ h₂ g v := by
    change f₁ (g • v) + f₂ (g • v) = g • (f₁ v + f₂ v); rw [h₁, h₂, smul_add]
  zero_mem' _ _ := (smul_zero _).symm
  neg_mem' {f} h g v := by change -(f (g • v)) = g • -(f v); rw [h, smul_neg]

/-- The ring $\mathrm{End}_G(V)$ of $G$-equivariant additive endomorphisms of $V$. -/
abbrev Group.GEnd (G V : Type*) [Group G] [AddCommGroup V] [DistribMulAction G V] :=
  Group.gEndSubring G V

/-- Two additive $G$-modules are $G$-isomorphic if they admit a $G$-equivariant `V ≃+ W`. -/
def Group.IsGModuleIso (G V W : Type*) [Group G] [AddCommGroup V] [AddCommGroup W]
    [DistribMulAction G V] [DistribMulAction G W] : Prop :=
  ∃ e : V ≃+ W, ∀ (g : G) (v : V), e (g • v) = g • e v

/-- An additive $G$-module $V$ is *irreducible* if nontrivial with only $\bot, \top$ invariant. -/
def Group.IsIrreducibleGModule (G V : Type*) [Group G] [AddCommGroup V] [DistribMulAction G V] :
    Prop :=
  Nontrivial V ∧ ∀ W : AddSubgroup V, (∀ g : G, ∀ w ∈ W, g • w ∈ W) → W = ⊥ ∨ W = ⊤

section IrreducibleGModules
open Group
variable {G V W : Type*} [Group G] [AddCommGroup V] [DistribMulAction G V]
  [AddCommGroup W] [DistribMulAction G W]

@[simp, grind =] theorem Group.mem_gEndSubring_iff {f : AddMonoid.End V} :
    f ∈ gEndSubring G V ↔ ∀ (g : G) (v : V), f (g • v) = g • f v := Iff.rfl

@[simp] theorem Group.GEnd.map_smul (φ : GEnd G V) (g : G) (v : V) :
    φ.val (g • v) = g • φ.val v := φ.property g v

/-- Scalar multiplication by $\mathrm{End}_G(V)$ commutes with the action of $G$ on $V$. -/
theorem Group.GEnd.smul_comm (φ : GEnd G V) (g : G) (v : V) : φ • (g • v) = g • (φ • v) :=
    φ.property g v

instance Group.instFiniteGEnd [Finite V] : Finite (GEnd G V) :=
  Finite.of_injective (fun φ : GEnd G V ↦ (φ.val : V → V)) fun _ _ h ↦ Subtype.ext (DFunLike.ext' h)

theorem Group.isGModuleIso_def :
    IsGModuleIso G V W ↔ ∃ e : V ≃+ W, ∀ (g : G) (v : V), e (g • v) = g • e v := Iff.rfl

/-- Reflexivity of $G$-module isomorphism. -/
theorem Group.IsGModuleIso.refl : IsGModuleIso G V V := ⟨AddEquiv.refl V, fun _ _ ↦ rfl⟩

/-- Symmetry of $G$-module isomorphism. -/
theorem Group.IsGModuleIso.symm (h : IsGModuleIso G V W) : IsGModuleIso G W V :=
  let ⟨e, he⟩ := h
  ⟨e.symm, fun g w ↦ e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply])⟩

/-- Transitivity of $G$-module isomorphism. -/
theorem Group.IsGModuleIso.trans {U : Type*} [AddCommGroup U] [DistribMulAction G U]
    (h₁ : IsGModuleIso G V W) (h₂ : IsGModuleIso G W U) : IsGModuleIso G V U :=
  let ⟨e₁, he₁⟩ := h₁; let ⟨e₂, he₂⟩ := h₂; ⟨e₁.trans e₂, fun g v ↦ by simp [he₁, he₂]⟩

/-- Isomorphic $G$-modules have the same cardinality. -/
theorem Group.IsGModuleIso.natCard_eq (h : IsGModuleIso G V W) : Nat.card V = Nat.card W :=
  let ⟨e, _⟩ := h; Nat.card_congr e.toEquiv

@[simp, grind =] theorem Group.isIrreducibleGModule_iff :
    IsIrreducibleGModule G V ↔
      Nontrivial V ∧ ∀ W : AddSubgroup V, (∀ g : G, ∀ w ∈ W, g • w ∈ W) → W = ⊥ ∨ W = ⊤ := Iff.rfl

private lemma isIrreducibleGModule_of_isGModuleIso (hiso : IsGModuleIso G V W)
    (hV : IsIrreducibleGModule G V) : IsIrreducibleGModule G W := by
  obtain ⟨e, he⟩ := hiso; obtain ⟨_, hirr⟩ := hV; refine ⟨e.symm.toEquiv.nontrivial, fun U hU ↦ ?_⟩
  rcases hirr (U.comap e.toAddMonoidHom)
      (fun g a ha ↦ show e (g • a) ∈ U by rw [he]; exact hU g (e a) ha) with hbot | htop
  · exact Or.inl (eq_bot_iff.mpr fun b hb ↦ by
      have h0 : e.symm b = 0 :=
        AddSubgroup.mem_bot.mp (hbot ▸ (show e (e.symm b) ∈ U by simpa using hb))
      rw [AddSubgroup.mem_bot, ← e.apply_symm_apply b, h0, map_zero])
  · exact Or.inr (eq_top_iff.mpr fun b _ ↦ by
      simpa using (htop ▸ trivial : e.symm b ∈ U.comap e.toAddMonoidHom))

/-- Irreducibility transfers across $G$-module isomorphisms. -/
theorem Group.IsIrreducibleGModule.congr (hiso : IsGModuleIso G V W) :
    IsIrreducibleGModule G V ↔ IsIrreducibleGModule G W :=
  ⟨isIrreducibleGModule_of_isGModuleIso hiso, isIrreducibleGModule_of_isGModuleIso hiso.symm⟩

/-- **Schur's lemma (homomorphism form)**: any nonzero $G$-equivariant additive homomorphism
between irreducible $G$-modules is bijective. -/
theorem Group.IsIrreducibleGModule.bijective_of_hom_ne_zero
    (hV : IsIrreducibleGModule G V) (hW : IsIrreducibleGModule G W)
    (f : V →+ W) (heq : ∀ (g : G) (v : V), f (g • v) = g • f v) (hf : f ≠ 0) :
    Function.Bijective f :=
  ⟨(AddMonoidHom.ker_eq_bot_iff f).mp ((hV.2 f.ker fun g v hv ↦ by
      rw [AddMonoidHom.mem_ker] at hv ⊢; rw [heq, hv, smul_zero]).resolve_right fun htop ↦
      hf (by ext v; exact AddMonoidHom.mem_ker.mp (htop ▸ trivial : v ∈ f.ker))),
    AddMonoidHom.range_eq_top.mp ((hW.2 f.range (by rintro g _ ⟨v, rfl⟩; exact ⟨g • v, heq g v⟩)
      ).resolve_left fun hbot ↦
      hf (by ext v; exact AddSubgroup.mem_bot.mp (hbot ▸ (⟨v, rfl⟩ : f v ∈ f.range))))⟩

/-- Every irreducible $G$-quotient of `Fin d → V` (for irreducible $V$) is $G$-isomorphic to $V$. -/
theorem Group.IsIrreducibleGModule.isGModuleIso_of_surjective_pi {d : ℕ}
    (hV : IsIrreducibleGModule G V) (hW : IsIrreducibleGModule G W)
    (q : (Fin d → V) →+ W) (heq : ∀ (g : G) (x : Fin d → V), q (g • x) = g • q x)
    (hsurj : Function.Surjective q) : IsGModuleIso G V W := by
  classical
  obtain ⟨i, hi⟩ : ∃ i : Fin d, q.comp (AddMonoidHom.single (fun _ : Fin d ↦ V) i) ≠ 0 := by
    by_contra hall; push Not at hall; have := hW.1
    obtain ⟨w, hw⟩ := exists_ne (0 : W); obtain ⟨x, rfl⟩ := hsurj w
    exact hw (by rw [← Finset.univ_sum_single x, map_sum]
                 exact Finset.sum_eq_zero fun i _ ↦ congrArg (fun φ : V →+ W ↦ φ (x i)) (hall i))
  let f := q.comp (AddMonoidHom.single (fun _ : Fin d ↦ V) i)
  have hfeq : ∀ (g : G) (v : V), f (g • v) = g • f v := fun g v ↦ by
    have hs : Pi.single (M := fun _ : Fin d ↦ V) i (g • v) = g • Pi.single i v := by
      ext j; by_cases hj : j = i <;> simp [hj]
    change q (Pi.single i (g • v)) = g • q (Pi.single i v); rw [hs, heq]
  exact ⟨AddEquiv.ofBijective f (hV.bijective_of_hom_ne_zero hW f hfeq hi), hfeq⟩

/-- **Schur's lemma**: every nonzero element of $\mathrm{End}_G(V)$ is bijective. -/
theorem Group.IsIrreducibleGModule.bijective_of_ne_zero (hV : IsIrreducibleGModule G V)
    {φ : GEnd G V} (hφ : φ ≠ 0) : Function.Bijective φ.val :=
  hV.bijective_of_hom_ne_zero hV φ.val φ.property fun h0 ↦ hφ (Subtype.ext h0)

/-- **Schur's division ring**: $\mathrm{End}_G(V)$ is a division ring for irreducible $V$. -/
@[instance_reducible]
noncomputable def Group.IsIrreducibleGModule.gEndDivisionRing (hV : IsIrreducibleGModule G V) :
    DivisionRing (GEnd G V) := by
  classical
  let invFun : GEnd G V → GEnd G V := fun φ ↦
    if h : φ = 0 then 0 else
      let e := AddEquiv.ofBijective φ.val (hV.bijective_of_ne_zero h)
      ⟨e.symm.toAddMonoidHom, fun g v ↦ by
        change e.symm (g • v) = g • e.symm v; apply e.injective; rw [e.apply_symm_apply]
        change g • v = φ.val (g • e.symm v); rw [φ.property]
        exact congrArg (g • ·) (e.apply_symm_apply v).symm⟩
  exact { (inferInstance : Ring (GEnd G V)) with
    inv := invFun, inv_zero := by simp [invFun], nnqsmul := _, qsmul := _,
    exists_pair_ne := have := hV.1; let ⟨v₀, hv₀⟩ := exists_ne (0 : V)
      ⟨1, 0, fun h ↦ hv₀ (by simpa using congrArg (fun φ : GEnd G V ↦ φ.val v₀) h)⟩,
    mul_inv_cancel := fun φ hφ ↦ by
      ext v; change φ.val ((invFun φ).val v) = v; simp only [invFun, hφ, ↓reduceDIte]
      exact (AddEquiv.ofBijective φ.val (hV.bijective_of_ne_zero hφ)).apply_symm_apply v }

/-- **Schur–Wedderburn finite field**: $\mathrm{End}_G(V)$ is a field for finite irreducible $V$. -/
@[instance_reducible]
noncomputable def Group.IsIrreducibleGModule.gEndField [Finite V] (hV : IsIrreducibleGModule G V) :
    Field (GEnd G V) :=
  let _ : DivisionRing (GEnd G V) := hV.gEndDivisionRing; littleWedderburn (GEnd G V)

/-- For a finite irreducible $G$-module $V$, $|V| = |\mathrm{End}_G(V)|^{\dim}$. -/
theorem Group.IsIrreducibleGModule.natCard_eq_pow_finrank [Finite V]
    (hV : IsIrreducibleGModule G V) :
    Nat.card V = Nat.card (GEnd G V) ^ Module.finrank (GEnd G V) V :=
  let _ : Field (GEnd G V) := hV.gEndField; Module.natCard_eq_pow_finrank (K := GEnd G V) (V := V)

/-- For finite irreducible $V$ of prime exponent $p$, $p \mid |\mathrm{End}_G(V)|$. -/
theorem Group.IsIrreducibleGModule.prime_dvd_natCard_gEnd [Finite V]
    (hV : IsIrreducibleGModule G V) {p : ℕ} (hp : p.Prime) (hexp : ∀ v : V, p • v = 0) :
    p ∣ Nat.card (GEnd G V) ∧ p ≤ Nat.card (GEnd G V) := by
  let _ : Field (GEnd G V) := hV.gEndField
  have hdvd : p ∣ Nat.card (GEnd G V) :=
    ((hp.eq_one_or_self_of_dvd _ (addOrderOf_dvd_of_nsmul_eq_zero
      (show p • (1 : GEnd G V) = 0 by ext v; simpa using hexp v))
      ).resolve_left fun h1 ↦ one_ne_zero (by
        have h0 := addOrderOf_nsmul_eq_zero (1 : GEnd G V); rwa [h1, one_smul] at h0)) ▸
      addOrderOf_dvd_natCard (1 : GEnd G V)
  exact ⟨hdvd, Nat.le_of_dvd Nat.card_pos hdvd⟩

/-- If $G$ acts via commuting operators on finite irreducible $V$, $|\mathrm{End}_G(V)| = |V|$. -/
theorem Group.IsIrreducibleGModule.finrank_eq_one_and_natCard_gEnd_eq_of_comm [Finite V]
    (hV : IsIrreducibleGModule G V)
    (hcomm : ∀ (g₁ g₂ : G) (v : V), g₁ • (g₂ • v) = g₂ • (g₁ • v)) :
    Module.finrank (GEnd G V) V = 1 ∧ Nat.card (GEnd G V) = Nat.card V := by
  let _ : Field (GEnd G V) := hV.gEndField; have := hV.1; obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let W := Submodule.span (GEnd G V) {v₀}
  have hWtop : W = ⊤ := eq_top_iff.mpr fun v _ ↦ show v ∈ W.toAddSubgroup by
    rw [(hV.2 W.toAddSubgroup fun g w hw ↦
      W.smul_mem ⟨DistribMulAction.toAddMonoidEnd G V g, hcomm g⟩ hw).resolve_left fun hbot ↦
      hv₀ (AddSubgroup.mem_bot.mp (hbot ▸ Submodule.subset_span (Set.mem_singleton v₀)))]; trivial
  have hfr : Module.finrank (GEnd G V) V = 1 := le_antisymm
    (by rw [← finrank_top (R := GEnd G V) (M := V), ← hWtop]
        simpa using finrank_span_le_card ({v₀} : Set V)) Module.finrank_pos
  exact ⟨hfr, by have h := hV.natCard_eq_pow_finrank; rw [hfr, pow_one] at h; exact h.symm⟩

/-- For trivial action on finite irreducible $V$, $|V|$ is prime and $= |\mathrm{End}_G(V)|$. -/
theorem Group.IsIrreducibleGModule.prime_natCard_and_gEnd_eq_of_trivial [Finite V]
    (hV : IsIrreducibleGModule G V) (htriv : ∀ (g : G) (v : V), g • v = v) :
    Nat.Prime (Nat.card V) ∧ Nat.card (GEnd G V) = Nat.card V := by
  have := hV.1; let p := (Nat.card V).minFac
  have hp : p.Prime := Nat.minFac_prime (Finite.one_lt_card (α := V)).ne'
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨v, hv⟩ := exists_prime_addOrderOf_dvd_card' (G := V) p (Nat.minFac_dvd _)
  have htop : AddSubgroup.zmultiples v = ⊤ := (hV.2 _ fun _ _ hw ↦ by rwa [htriv]).resolve_left
    fun hbot ↦ hp.ne_one (hv.symm.trans ((AddSubgroup.mem_bot.mp
      (hbot ▸ AddSubgroup.mem_zmultiples v)) ▸ addOrderOf_zero))
  exact ⟨by rw [← Nat.card_congr AddSubgroup.topEquiv.toEquiv, ← htop, Nat.card_zmultiples, hv]
            exact hp, (hV.finrank_eq_one_and_natCard_gEnd_eq_of_comm fun _ _ _ ↦ by simp [htriv]).2⟩

/-- Every abelian minimal normal $N \trianglelefteq G$ yields an irreducible $G$-module. -/
theorem PaperLib.Subgroup.IsMinimalNormal.isIrreducibleGModule {N : Subgroup G} [N.Normal]
    [IsMulCommutative N] (hN : PaperLib.Subgroup.IsMinimalNormal N) :
    let _ := N.conjugationAction; IsIrreducibleGModule G (Additive N) := by
  let _ := N.conjugationAction
  refine ⟨have := (Subgroup.nontrivial_iff_ne_bot N).mpr hN.ne_bot; Additive.ofMul.nontrivial,
    fun W hW ↦ ?_⟩
  let K' : Subgroup G := (AddSubgroup.toSubgroup W).map N.subtype
  have hK'n : K'.Normal := ⟨fun _ hx g ↦ let ⟨y, hy, h⟩ := Subgroup.mem_map.mp hx
    h ▸ Subgroup.mem_map.mpr ⟨g • y, hW g (Additive.ofMul y) hy,
      Subgroup.coe_conjugationAction_smul N g y⟩⟩
  rcases hN.eq_bot_or_eq_self hK'n (Subgroup.map_subtype_le _) with hbot | htop
  · exact Or.inl (eq_bot_iff.mpr fun x hx ↦ Additive.toMul.injective (Subtype.ext
      (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_map_of_mem N.subtype hx))))
  · exact Or.inr (eq_top_iff.mpr fun x _ ↦
      let ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp (htop.symm ▸ x.toMul.property : (x.toMul : G) ∈ K')
      (Additive.toMul.injective (Subtype.ext hyx) : Additive.ofMul y = x) ▸ hy)

end IrreducibleGModules

/-! ### Derivations vanishing on a subset and complement counting -/

section ComplementDerivations
open Group Subgroup groupCohomology
attribute [local instance] Subgroup.conjugationAction

/-- The $\mathrm{End}_G(N)$-submodule of $1$-cocycles $\delta : H \to N$ vanishing on $X$. -/
def Subgroup.derivationSubmodule {G : Type*} [Group G] (N H : Subgroup G) [N.Normal]
    [IsMulCommutative N] (X : Set G) (hX : X ⊆ (H : Set G)) :
    Submodule (GEnd G (Additive N)) (H → Additive N) where
  carrier := {δ : H → Additive N | IsCocycle₁ δ ∧ ∀ x (hx : x ∈ X), δ ⟨x, hX hx⟩ = 0}
  add_mem' h₁ h₂ := ⟨fun a b ↦ by simp only [Pi.add_apply, h₁.1 a b, h₂.1 a b, smul_add]; abel,
    fun x hx ↦ by simp [h₁.2 x hx, h₂.2 x hx]⟩
  zero_mem' := ⟨fun _ _ ↦ by simp, fun _ _ ↦ rfl⟩
  smul_mem' φ δ hδ := ⟨fun a b ↦ by
    simp only [Pi.smul_apply, hδ.1 a b, smul_add]
    change φ.val ((a : G) • δ b) + φ.val (δ a) =
        (a : G) • φ.val (δ b) + φ.val (δ a); rw [φ.property],
    fun x hx ↦ by simp [hδ.2 x hx]⟩

variable {G : Type*} [Group G] {N H : Subgroup G} [N.Normal] [IsMulCommutative N]

@[simp, grind =] theorem Subgroup.mem_derivationSubmodule_iff {X : Set G} (hX : X ⊆ (H : Set G))
    {δ : H → Additive N} :
    δ ∈ derivationSubmodule N H X hX ↔ IsCocycle₁ δ ∧ ∀ x (hx : x ∈ X), δ ⟨x, hX hx⟩ = 0 := Iff.rfl

/-- Bijection between complements of abelian $N \trianglelefteq G$ containing $X \subseteq H$ and
$1$-cocycles $\delta : H \to \mathrm{Additive}(N)$ vanishing on $X$. -/
noncomputable def Subgroup.complementsContainingEquivDerivation
    (hNH : N.IsComplement' H) (X : Set G) (hX : X ⊆ (H : Set G)) :
    {K : Subgroup G // N.IsComplement' K ∧ X ⊆ (K : Set G)} ≃ derivationSubmodule N H X hX :=
  let extCoc : derivationSubmodule N H X hX → G → Additive N := fun δ g ↦
    Additive.ofMul ⟨(hNH.equiv g).1.val, (hNH.equiv g).1.property⟩ +
      δ.val ⟨(hNH.equiv g).2.val, (hNH.equiv g).2.property⟩
  have hext_mul : ∀ (δ : derivationSubmodule N H X hX) (n : N) (h : H),
      extCoc δ ((n : G) * (h : G)) = Additive.ofMul n + δ.val h := fun δ n h ↦ by
    have he := hNH.equiv.apply_symm_apply (⟨n.val, n.property⟩, ⟨h.val, h.property⟩)
    simp only [extCoc, (Subtype.ext (congrArg (fun p ↦ p.1.val) he) :
      (⟨(hNH.equiv ((n : G) * h)).1.val, _⟩ : N) = n),
      (Subtype.ext (congrArg (fun p ↦ p.2.val) he) : (⟨(hNH.equiv
          ((n : G) * h)).2.val, _⟩ : H) = h)]
  have hext_coc : ∀ δ : derivationSubmodule N H X hX, IsCocycle₁ (extCoc δ) := fun δ g₁ g₂ ↦ by
    obtain ⟨⟨⟨a₁', ha₁⟩, ⟨b₁', hb₁⟩⟩, rfl⟩ := hNH.surjective g₁
    obtain ⟨⟨⟨a₂', ha₂⟩, ⟨b₂', hb₂⟩⟩, rfl⟩ := hNH.surjective g₂
    let a₁ : N := ⟨a₁', ha₁⟩; let a₂ : N := ⟨a₂', ha₂⟩
    let b₁ : H := ⟨b₁', hb₁⟩; let b₂ : H := ⟨b₂', hb₂⟩
    have heq : ((a₁ : G) * b₁) * ((a₂ : G) * b₂) =
        ((a₁ * ((b₁ : G) • a₂) : N) : G) * ((b₁ * b₂ : H) : G) := by
      simp only [coe_mul, coe_conjugationAction_smul]; group
    have htriv : ∀ v : Additive N, ((a₁ : G) * b₁) • v = (b₁ : G) • v := fun v ↦ by
      rw [mul_smul]; exact Additive.toMul.injective (conjugationAction_coe_smul a₁ _)
    change extCoc δ (((a₁ : G) * b₁) * ((a₂ : G) * b₂)) =
      ((a₁ : G) * b₁) • extCoc δ ((a₂ : G) * b₂) + extCoc δ ((a₁ : G) * b₁)
    rw [heq, hext_mul, hext_mul δ a₂ b₂, hext_mul δ a₁ b₁, htriv, smul_add, ofMul_mul,
      Additive.ofMul_smul, δ.property.1 b₁ b₂]
    change Additive.ofMul a₁ + (b₁ : G) • Additive.ofMul a₂ + ((b₁ : G) • δ.val b₂ + δ.val b₁) =
      (b₁ : G) • Additive.ofMul a₂ + (b₁ : G) • δ.val b₂ + (Additive.ofMul a₁ + δ.val b₁); abel
  have hext_n : ∀ (δ : derivationSubmodule N H X hX) (n : N), extCoc δ n = Additive.ofMul n :=
    fun δ n ↦ by simpa [map_one_of_isCocycle₁ δ.property.1] using hext_mul δ n 1
  { toFun := fun K ↦
      ⟨fun h ↦ Additive.ofMul (K.property.1.crossedProjection h),
        fun a b ↦ congrArg Additive.ofMul (K.property.1.isMulCocycle₁_crossedProjection a b),
        fun x hx ↦ congrArg Additive.ofMul ((K.property.1.crossedProjection_eq_one_iff x).mpr
            (K.property.2 hx))⟩
    invFun := fun δ ↦
      ⟨zeroLocus (hext_coc δ), isComplement'_zeroLocus (hext_coc δ) (hext_n δ), fun x hx ↦ by
        rw [SetLike.mem_coe, mem_zeroLocus]; simpa [δ.property.2 x hx] using hext_mul δ 1 ⟨x, hX
            hx⟩⟩
    left_inv := fun K ↦ Subtype.ext <| by
      ext g; obtain ⟨⟨⟨a', ha⟩, ⟨b', hb⟩⟩, rfl⟩ := hNH.surjective g
      let a : N := ⟨a', ha⟩; let b : H := ⟨b', hb⟩; dsimp only; rw [mem_zeroLocus]
      change extCoc _ ((a : G) * b) = 0 ↔ (a : G) * b ∈ K.val
      rw [hext_mul, ← K.property.1.crossedProjection_eq_one_iff,
          K.property.1.isMulCocycle₁_crossedProjection,
        K.property.1.crossedProjection_coe, conjugationAction_coe_smul, mul_comm]
      exact ⟨fun h0 ↦ Additive.ofMul.injective h0, congrArg Additive.ofMul⟩
    right_inv := fun ⟨δ, hδ⟩ ↦ Subtype.ext <| funext fun h ↦ by
      change Additive.ofMul ((isComplement'_zeroLocus (hext_coc ⟨δ, hδ⟩)
        (hext_n ⟨δ, hδ⟩)).crossedProjection h) = δ h
      rw [crossedProjection_zeroLocus (hext_coc ⟨δ, hδ⟩) (hext_n ⟨δ, hδ⟩), ofMul_toMul]
      simpa using hext_mul ⟨δ, hδ⟩ 1 h }

/-- The number of complements of abelian minimal normal $N$ containing $X \subseteq H$ is a power of
$|\mathrm{End}_G(N)|$. -/
theorem Subgroup.natCard_complements_eq_pow_finrank [Finite G]
    (hN : PaperLib.Subgroup.IsMinimalNormal N)
    (hNH : N.IsComplement' H) (X : Set G) (hX : X ⊆ (H : Set G)) :
    Nat.card {K : Subgroup G // N.IsComplement' K ∧ X ⊆ (K : Set G)} =
      Nat.card (GEnd G (Additive N)) ^
        Module.finrank (GEnd G (Additive N)) (derivationSubmodule N H X hX) := by
  let _ : Field (GEnd G (Additive N)) := hN.isIrreducibleGModule.gEndField
  rw [Nat.card_congr (complementsContainingEquivDerivation hNH X hX)]
  exact Module.natCard_eq_pow_finrank (K := GEnd G (Additive N)) (V := derivationSubmodule N H X hX)

/-- Sharp complement-count step bound: `< |N|^k` implies `* |End_G(N)| ≤ |N|^k`. -/
theorem Subgroup.natCard_complements_mul_gEnd_le_of_lt_pow [Finite G]
    (hN : PaperLib.Subgroup.IsMinimalNormal N)
    (hNH : N.IsComplement' H) (X : Set G) (hX : X ⊆ (H : Set G)) {k : ℕ}
    (hlt : Nat.card {K : Subgroup G // N.IsComplement' K ∧ X ⊆ (K : Set G)} < (Nat.card N) ^ k) :
    Nat.card {K : Subgroup G // N.IsComplement' K ∧ X ⊆ (K : Set G)} *
      Nat.card (GEnd G (Additive N)) ≤ (Nat.card N) ^ k := by
  let _ : Field (GEnd G (Additive N)) := hN.isIrreducibleGModule.gEndField
  have hq : 1 < Nat.card (GEnd G (Additive N)) := Finite.one_lt_card
  have hcardN : Nat.card N = Nat.card (GEnd G (Additive N)) ^
      Module.finrank (GEnd G (Additive N)) (Additive N) :=
    (Nat.card_congr Additive.ofMul).trans hN.isIrreducibleGModule.natCard_eq_pow_finrank
  rw [natCard_complements_eq_pow_finrank hN hNH X hX, hcardN, ← pow_mul] at hlt ⊢
  rw [← pow_succ]; exact Nat.pow_le_pow_right hq.le ((Nat.pow_lt_pow_iff_right hq).mp hlt)

end ComplementDerivations

/-! ### Chief-factor conjugation actions, crown kernels, and Gaschütz's crown theorem -/

/-- The canonical conjugation action of $G$ on a normal section $N / (K \cap N)$. -/
@[instance_reducible]
def Subgroup.normalSectionConjAction {G : Type*} [Group G] (K N : Subgroup G)
    [K.Normal] [N.Normal] : MulDistribMulAction G (N ⧸ K.subgroupOf N) where
  smul g := QuotientGroup.map (K.subgroupOf N) (K.subgroupOf N)
    (MulAut.conjNormal (H := N) g).toMonoidHom fun _ hx ↦ ‹K.Normal›.conj_mem _ hx g
  one_smul x := QuotientGroup.induction_on x fun _ ↦ by
    change QuotientGroup.mk (MulAut.conjNormal 1 _) = QuotientGroup.mk _; simp
  mul_smul g₁ g₂ x := QuotientGroup.induction_on x fun _ ↦ by
    change QuotientGroup.mk (MulAut.conjNormal (g₁ * g₂) _) = _; rw [map_mul]; rfl
  smul_one _ := map_one _
  smul_mul _ := map_mul _

/-- The centralizer $C_G(V) = \{g \in G \mid \forall v \in V,\, g \cdot v = v\}$. -/
def Group.moduleCentralizer (G V : Type*) [Group G] [AddCommGroup V] [DistribMulAction G V] :
    Subgroup G where
  carrier := {g : G | ∀ v : V, g • v = v}
  mul_mem' ha hb v := by rw [mul_smul, hb, ha]
  one_mem' v := one_smul G v
  inv_mem' ha v := by rw [inv_smul_eq_iff, ha]

instance Group.instNormalModuleCentralizer {G V : Type*} [Group G] [AddCommGroup V]
    [DistribMulAction G V] : (Group.moduleCentralizer G V).Normal where
  conj_mem _ hc g v := by rw [mul_smul, mul_smul, hc (g⁻¹ • v), smul_inv_smul]

section CrownDefs
attribute [local instance] Subgroup.normalSectionConjAction

/-- The generating family of normal subgroups $K \le C_G(V)$ defining the crown kernel $R_G(V)$. -/
def Group.crownGenerators (G V : Type*) [Group G] [AddCommGroup V] [DistribMulAction G V] :
    Set (Subgroup G) :=
  let C := Group.moduleCentralizer G V
  {K : Subgroup G | ∃ (_ : K.Normal), K ≤ C ∧ ∃ (_ : IsMulCommutative (C ⧸ K.subgroupOf C)),
    Group.IsGModuleIso G (Additive (C ⧸ K.subgroupOf C)) V ∧
    ∃ M : Subgroup G, K ≤ M ∧ M ⊔ C = ⊤ ∧ M ⊓ C = K}

/-- The **crown kernel** $R_G(V) = C_G(V) \cap \bigcap \mathrm{crownGenerators}(G, V)$. -/
def Group.crownKernel (G V : Type*) [Group G] [AddCommGroup V] [DistribMulAction G V] :
    Subgroup G := Group.moduleCentralizer G V ⊓ sInf (Group.crownGenerators G V)

/-- The **$V$-rank** $\delta_G(V)$ of a $G$-module $V$. -/
noncomputable def Group.crownRank (G V : Type*) [Group G] [AddCommGroup V]
    [DistribMulAction G V] : ℕ :=
  Nat.log (Nat.card V) (Nat.card (Group.moduleCentralizer G V ⧸
    (Group.crownKernel G V).subgroupOf (Group.moduleCentralizer G V)))
end CrownDefs

section CrownTheory
open Group Subgroup QuotientGroup
variable {G : Type*} [Group G]
attribute [local instance] Subgroup.conjugationAction Subgroup.normalSectionConjAction

@[simp] theorem Subgroup.normalSectionConjAction_mk (K N : Subgroup G) [K.Normal] [N.Normal]
    (g : G) (n : N) :
    g • (n : N ⧸ K.subgroupOf N) = ((MulAut.conjNormal g n : N) : N ⧸ K.subgroupOf N) := rfl

/-- Canonical isomorphism between `N ⧸ K.subgroupOf N` and `N.map (QuotientGroup.mk' K)`. -/
noncomputable def Subgroup.normalSectionEquivMap (K N : Subgroup G) [K.Normal] :
    (N ⧸ K.subgroupOf N) ≃* N.map (mk' K) :=
  let f : N →* N.map (mk' K) :=
      ((mk' K).comp N.subtype).codRestrict _ fun x ↦ mem_map_of_mem _ x.property
  have hker : f.ker = K.subgroupOf N := by
    ext n; rw [MonoidHom.mem_ker, mem_subgroupOf, Subtype.ext_iff]; exact eq_one_iff (n : G)
  (quotientMulEquivOfEq hker.symm).trans
    (quotientKerEquivOfSurjective f fun ⟨_, n, hn, h⟩ ↦ ⟨⟨n, hn⟩, Subtype.ext h⟩)

@[simp] theorem Subgroup.normalSectionEquivMap_mk (K N : Subgroup G) [K.Normal] (n : N) :
    (normalSectionEquivMap K N (n : N ⧸ K.subgroupOf N) : G ⧸ K) = mk' K (n : G) := rfl

/-- For abelian $N \trianglelefteq G$, `moduleCentralizer G (Additive N)` equals `centralizer N`. -/
theorem Group.moduleCentralizer_additive_eq_centralizer (N : Subgroup G) [N.Normal]
    [IsMulCommutative N] : moduleCentralizer G (Additive N) = centralizer (N : Set G) := by
  ext g; rw [mem_centralizer_iff]; refine ⟨fun hg n hn ↦ (mul_inv_eq_iff_eq_mul.mp ?_).symm,
    fun hg v ↦ Additive.toMul.injective (Subtype.ext ?_)⟩
  · simpa [coe_conjugationAction_smul] using
      congrArg (fun x : Additive N ↦ (x.toMul : G)) (hg (Additive.ofMul ⟨n, hn⟩))
  · rw [Additive.toMul_smul, coe_conjugationAction_smul, ← hg _ v.toMul.property,
      mul_inv_cancel_right]

/-- $(K, N)$ is a *complemented chief factor* if $K \le N$ is a chief step complemented in $G/K$. -/
def Subgroup.IsComplementedChiefFactor (K N : Subgroup G) : Prop :=
  ∃ (hK : K.Normal) (hN : N.Normal), K ≤ N ∧ PaperLib.NormalSubgroup.IsChiefStep ⟨K, hK⟩ ⟨N, hN⟩ ∧
    ∃ M : Subgroup G, K ≤ M ∧ M ⊔ N = ⊤ ∧ M ⊓ N = K

theorem Subgroup.isComplementedChiefFactor_def (K N : Subgroup G) :
    IsComplementedChiefFactor K N ↔
      ∃ (hK : K.Normal) (hN : N.Normal), K ≤ N ∧
        PaperLib.NormalSubgroup.IsChiefStep ⟨K, hK⟩ ⟨N, hN⟩ ∧
        ∃ M : Subgroup G, K ≤ M ∧ M ⊔ N = ⊤ ∧ M ⊓ N = K := Iff.rfl

theorem Group.crownKernel_def (V : Type*) [AddCommGroup V] [DistribMulAction G V] :
    crownKernel G V = moduleCentralizer G V ⊓ sInf (crownGenerators G V) := rfl

theorem Group.crownKernel_le_moduleCentralizer (V : Type*) [AddCommGroup V]
    [DistribMulAction G V] : crownKernel G V ≤ moduleCentralizer G V := inf_le_left

theorem Group.crownRank_def (V : Type*) [AddCommGroup V] [DistribMulAction G V] :
    crownRank G V = Nat.log (Nat.card V) (Nat.card (moduleCentralizer G V ⧸
      (crownKernel G V).subgroupOf (moduleCentralizer G V))) := rfl

private lemma bot_subgroupOf_eq_bot (N : Subgroup G) : (⊥ : Subgroup G).subgroupOf N = ⊥ := by
  ext; simp

private lemma mem_mul_of_sup {A B : Subgroup G} [A.Normal] {x : G} (hx : x ∈ A ⊔ B) :
    ∃ a ∈ A, ∃ b ∈ B, a * b = x := Set.mem_mul.mp (by rw [← normal_mul]; exact hx)

private lemma sup_inf_of_le_of_normal {A B C : Subgroup G} [A.Normal] (hAC : A ≤ C) :
    (A ⊔ B) ⊓ C = A ⊔ (B ⊓ C) :=
  SetLike.ext' (by rw [coe_inf, normal_mul, normal_mul, mul_inf_assoc A B C hAC])

private lemma isGModuleIso_bot_quotient (N : Subgroup G) [N.Normal] [IsMulCommutative N] :
    ∃ (_ : IsMulCommutative (N ⧸ (⊥ : Subgroup G).subgroupOf N)),
      IsGModuleIso G (Additive N) (Additive (N ⧸ (⊥ : Subgroup G).subgroupOf N)) := by
  let e := (quotientMulEquivOfEq (bot_subgroupOf_eq_bot N)).trans quotientBot
  have : IsMulCommutative (N ⧸ (⊥ : Subgroup G).subgroupOf N) := e.symm.surjective.isMulCommutative
  have hiso : IsGModuleIso G (Additive (N ⧸ (⊥ : Subgroup G).subgroupOf N)) (Additive N) :=
    ⟨e.toAdditive, fun g x ↦ by
      obtain ⟨q, rfl⟩ := Additive.ofMul.surjective x
      refine QuotientGroup.induction_on q fun _ ↦ Additive.toMul.injective (Subtype.ext ?_)
      rw [Additive.toMul_smul, coe_conjugationAction_smul]; rfl⟩
  exact ⟨inferInstance, hiso.symm⟩

private lemma isIrreducibleGModule_quotient_iff_isMinimalNormal_map {K N : Subgroup G}
    [K.Normal] [N.Normal] [IsMulCommutative (N ⧸ K.subgroupOf N)] :
    IsIrreducibleGModule G (Additive (N ⧸ K.subgroupOf N)) ↔
      PaperLib.Subgroup.IsMinimalNormal (N.map (mk' K)) := by
  let e := normalSectionEquivMap K N
  have hconj : ∀ (g : G) (x : N ⧸ K.subgroupOf N),
      (e (g • x) : G ⧸ K) = mk' K g * (e x : G ⧸ K) * (mk' K g)⁻¹ := fun g x ↦
    QuotientGroup.induction_on x fun c ↦ by
      change mk' K (g * (c : G) * g⁻¹) = mk' K g * mk' K (c : G) * (mk' K g)⁻¹; simp
  refine ⟨fun hirr ↦ ?_, fun hmin ↦ ?_⟩
  · have := hirr.1; have : Nontrivial (N ⧸ K.subgroupOf N) := Additive.ofMul.nontrivial
    refine ⟨inferInstance, (nontrivial_iff_ne_bot _).mp e.symm.toEquiv.nontrivial,
      fun L hLn hLC ↦ ?_⟩
    let W : AddSubgroup (Additive (N ⧸ K.subgroupOf N)) :=
      ((L.subgroupOf (N.map (mk' K))).comap e.toMonoidHom).toAddSubgroup
    rcases hirr.2 W (fun g w hw ↦ by
      change (e (g • w.toMul) : G ⧸ K) ∈ L; rw [hconj]; exact hLn.conj_mem _ hw (mk' K g)) with
      hbot | htop
    · exact Or.inl (eq_bot_iff.mpr fun _ hx ↦ by
        obtain ⟨c, hc, rfl⟩ := mem_map.mp (hLC hx)
        have h1 : Additive.ofMul ((⟨c, hc⟩ : N) : N ⧸ K.subgroupOf N) ∈ W := hx
        rw [hbot, AddSubgroup.mem_bot] at h1
        exact (eq_one_iff c).mpr ((eq_one_iff (⟨c, hc⟩ : N)).mp (Additive.ofMul.injective h1)))
    · exact Or.inr (le_antisymm hLC fun _ hx ↦ let ⟨c, hc, h⟩ := mem_map.mp hx
        h ▸ (show Additive.ofMul ((⟨c, hc⟩ : N) : N ⧸ K.subgroupOf N) ∈ W by rw [htop]; trivial))
  · have : IsMulCommutative (N.map (mk' K)) := e.surjective.isMulCommutative
    obtain ⟨hnt, hmin'⟩ := hmin.isIrreducibleGModule
    have : Nontrivial (Additive (N.map (mk' K))) := hnt
    refine ⟨e.toAdditive.toEquiv.nontrivial, fun W hW ↦ ?_⟩
    rcases hmin' (W.map e.toAdditive.toAddMonoidHom) (fun gbar w hw ↦ by
      obtain ⟨x, hx, rfl⟩ := AddSubgroup.mem_map.mp hw; obtain ⟨g, rfl⟩ := mk'_surjective K gbar
      refine AddSubgroup.mem_map.mpr ⟨g • x, hW g x hx, Additive.toMul.injective (Subtype.ext ?_)⟩
      change (e (g • x.toMul) : G ⧸ K) = ((mk' K g • e x.toMul : N.map (mk' K)) : G ⧸ K)
      rw [hconj, coe_conjugationAction_smul]) with hbot | htop
    · exact Or.inl (eq_bot_iff.mpr fun x hx ↦ e.toAdditive.injective
        (AddSubgroup.mem_bot.mp (hbot ▸ AddSubgroup.mem_map_of_mem e.toAdditive.toAddMonoidHom hx)))
    · exact Or.inr (eq_top_iff.mpr fun x _ ↦
        let ⟨_, hy, hyx⟩ := AddSubgroup.mem_map.mp
          (show e.toAdditive x ∈ W.map e.toAdditive.toAddMonoidHom by rw [htop]; trivial)
        e.toAdditive.injective hyx ▸ hy)

private lemma isGModuleIso_quotient_of_sup_inf {K₁ N₁ K₂ N₂ : Subgroup G}
    [K₁.Normal] [N₁.Normal] [K₂.Normal] [N₂.Normal]
    (hN₁N₂ : N₁ ≤ N₂) (hsup : N₁ ⊔ K₂ = N₂) (hinf : N₁ ⊓ K₂ = K₁)
    [IsMulCommutative (N₁ ⧸ K₁.subgroupOf N₁)] :
    ∃ (_ : IsMulCommutative (N₂ ⧸ K₂.subgroupOf N₂)),
      IsGModuleIso G (Additive (N₁ ⧸ K₁.subgroupOf N₁)) (Additive (N₂ ⧸ K₂.subgroupOf N₂)) := by
  let φ := (mk' (K₂.subgroupOf N₂)).comp (inclusion hN₁N₂)
  have hsurj : Function.Surjective φ := fun q ↦ QuotientGroup.induction_on q fun x ↦ by
    obtain ⟨n₁, hn₁, k₂, hk₂, hnk⟩ := mem_mul_of_sup (by rw [hsup]; exact x.property)
    refine ⟨⟨n₁, hn₁⟩, QuotientGroup.eq.mpr ?_⟩
    change (n₁ : G)⁻¹ * (x : G) ∈ K₂; rw [← hnk, inv_mul_cancel_left]; exact hk₂
  have hker : φ.ker = K₁.subgroupOf N₁ := by
    ext n₁; rw [MonoidHom.mem_ker, mem_subgroupOf]
    change QuotientGroup.mk (⟨(n₁ : G), hN₁N₂ n₁.property⟩ : N₂) = 1 ↔ (n₁ : G) ∈ K₁
    rw [eq_one_iff, mem_subgroupOf, ← hinf]; exact ⟨fun hk₂ ↦ ⟨n₁.property, hk₂⟩, fun h ↦ h.2⟩
  let e := (quotientMulEquivOfEq hker.symm).trans (quotientKerEquivOfSurjective φ hsurj)
  refine ⟨e.surjective.isMulCommutative, e.toAdditive, fun _ x ↦ ?_⟩
  obtain ⟨q, rfl⟩ := Additive.ofMul.surjective x; exact QuotientGroup.induction_on q fun _ ↦ rfl

private lemma isGModuleIso_quotient_inf_of_sup_eq {R K C : Subgroup G}
    [R.Normal] [K.Normal] [C.Normal] (hRC : R ≤ C) (hsup : R ⊔ K = C)
    [IsMulCommutative (C ⧸ R.subgroupOf C)] [IsMulCommutative (C ⧸ K.subgroupOf C)] :
    ∃ (_ : IsMulCommutative (C ⧸ (R ⊓ K).subgroupOf C)),
      IsGModuleIso G (Additive (C ⧸ (R ⊓ K).subgroupOf C))
        (Additive (C ⧸ R.subgroupOf C) × Additive (C ⧸ K.subgroupOf C)) := by
  let φ := (mk' (R.subgroupOf C)).prod (mk' (K.subgroupOf C))
  have hsurj : Function.Surjective φ := fun ⟨q₁, q₂⟩ ↦
    QuotientGroup.induction_on q₁ fun c₁ ↦ QuotientGroup.induction_on q₂ fun c₂ ↦ by
      obtain ⟨r, hr, k, hk, hrk⟩ :=
        mem_mul_of_sup (by rw [hsup]; exact C.mul_mem (C.inv_mem c₁.property) c₂.property)
      refine ⟨⟨(c₁ : G) * r, C.mul_mem c₁.property (hRC hr)⟩,
        Prod.ext (QuotientGroup.eq.mpr ?_) (QuotientGroup.eq.mpr ?_)⟩
      · change ((c₁ : G) * r)⁻¹ * c₁ ∈ R; simpa [mul_assoc] using R.inv_mem hr
      · change ((c₁ : G) * r)⁻¹ * c₂ ∈ K
        rw [mul_inv_rev, mul_assoc, ← hrk, inv_mul_cancel_left]; exact hk
  have hker : φ.ker = (R ⊓ K).subgroupOf C := by
    ext c; rw [MonoidHom.mem_ker, Prod.ext_iff, mem_subgroupOf]
    exact and_congr (eq_one_iff c) (eq_one_iff c)
  let e := (quotientMulEquivOfEq hker.symm).trans (quotientKerEquivOfSurjective φ hsurj)
  refine ⟨e.symm.surjective.isMulCommutative,
    { toFun := fun x ↦ (Additive.ofMul (e x.toMul).1, Additive.ofMul (e x.toMul).2)
      invFun := fun p ↦ Additive.ofMul (e.symm (p.1.toMul, p.2.toMul))
      left_inv := fun _ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp
      map_add' := fun x y ↦ Prod.ext
        (by change Additive.ofMul (e (x.toMul * y.toMul)).1 = _; rw [map_mul]; rfl)
        (by change Additive.ofMul (e (x.toMul * y.toMul)).2 = _; rw [map_mul]; rfl) },
    fun _ x ↦ by
      obtain ⟨q, rfl⟩ := Additive.ofMul.surjective x
      exact QuotientGroup.induction_on q fun _ ↦ Prod.ext rfl rfl⟩

private lemma map_inf_frattini_eq_bot_of_inf {R K C : Subgroup G}
    [R.Normal] [K.Normal]
    (hR : C.map (mk' R) ⊓ frattini (G ⧸ R) = ⊥) (hK : C.map (mk' K) ⊓ frattini (G ⧸ K) = ⊥) :
    C.map (mk' (R ⊓ K)) ⊓ frattini (G ⧸ (R ⊓ K)) = ⊥ := by
  let R' := R ⊓ K; refine eq_bot_iff.mpr fun x hx ↦ ?_; obtain ⟨g, rfl⟩ := mk'_surjective R' x
  have hmem : ∀ {L : Subgroup G} [L.Normal], R' ≤ L → C.map (mk' L) ⊓ frattini (G ⧸ L) = ⊥ →
      g ∈ L := fun {L} _ hRL hL ↦ by
    let p := QuotientGroup.map R' L (MonoidHom.id G) hRL
    have hp : Function.Surjective p := fun q ↦ let ⟨y, hy⟩ := mk'_surjective L q; ⟨mk' R' y, hy⟩
    obtain ⟨c, hc, hcg⟩ := mem_map.mp hx.1
    exact (eq_one_iff g).mp (mem_bot.mp (hL ▸
      ⟨mem_map.mpr ⟨c, hc, congrArg p hcg⟩, frattini_le_comap_frattini_of_surjective hp hx.2⟩))
  exact (eq_one_iff g).mpr ⟨hmem inf_le_left hR, hmem inf_le_right hK⟩

section WithModule
variable {V : Type*} [AddCommGroup V] [DistribMulAction G V]

@[simp, grind =] theorem Group.mem_moduleCentralizer_iff {g : G} :
    g ∈ moduleCentralizer G V ↔ ∀ v : V, g • v = v := Iff.rfl

/-- Isomorphic $G$-modules have the same centralizer in $G$. -/
theorem Group.moduleCentralizer_eq_of_isGModuleIso {W : Type*} [AddCommGroup W]
    [DistribMulAction G W] (h : IsGModuleIso G V W) :
    moduleCentralizer G V = moduleCentralizer G W := by
  obtain ⟨e, he⟩ := h; ext g; simp only [mem_moduleCentralizer_iff]
  exact ⟨fun hg w ↦ by have h2 := congrArg e (hg (e.symm w)); rwa [he, e.apply_symm_apply] at h2,
    fun hg v ↦ e.injective ((he g v).trans (hg (e v)))⟩

theorem Group.crownKernel_le_of_mem_crownGenerators {K : Subgroup G}
    (hK : K ∈ crownGenerators G V) : crownKernel G V ≤ K := inf_le_right.trans (sInf_le hK)

theorem Group.crownKernel_eq_sInf_of_nonempty (hne : (crownGenerators G V).Nonempty) :
    crownKernel G V = sInf (crownGenerators G V) :=
  let ⟨_, hK⟩ := hne; inf_eq_right.mpr ((sInf_le hK).trans hK.choose_spec.1)

instance Group.instNormalCrownKernel : (crownKernel G V).Normal :=
  have : (sInf (crownGenerators G V)).Normal :=
    ⟨fun x hx g ↦ mem_sInf.mpr fun K hK ↦ hK.choose.conj_mem x (mem_sInf.mp hx K hK) g⟩
  normal_inf_normal _ _

private lemma isGModuleIso_of_quotient_of_pi (hV : IsIrreducibleGModule G V) {R K N : Subgroup G}
    [R.Normal] [K.Normal] [N.Normal] (hRK : R ≤ K) (hKN : K ≤ N)
    (hstep : PaperLib.NormalSubgroup.IsChiefStep ⟨K, inferInstance⟩ ⟨N, inferInstance⟩)
    [IsMulCommutative (N ⧸ R.subgroupOf N)] {d : ℕ}
    (hiso : IsGModuleIso G (Additive (N ⧸ R.subgroupOf N)) (Fin d → V)) :
    ∃ (_ : IsMulCommutative (N ⧸ K.subgroupOf N)),
      IsGModuleIso G (Additive (N ⧸ K.subgroupOf N)) V := by
  let q := QuotientGroup.map (R.subgroupOf N) (K.subgroupOf N) (MonoidHom.id N) (comap_mono hRK)
  have hq_surj : Function.Surjective q := fun y ↦ QuotientGroup.induction_on y fun n ↦ ⟨n, rfl⟩
  have hcommK := hq_surj.isMulCommutative
  have hNK_irr := isIrreducibleGModule_quotient_iff_isMinimalNormal_map.mpr
    ((PaperLib.NormalSubgroup.isChiefStep_iff_isMinimalNormal_map (M := ⟨K, inferInstance⟩)
      (N := ⟨N, inferInstance⟩) hKN).mp hstep)
  obtain ⟨e, he⟩ := hiso; let q_add := (MonoidHom.toAdditive q).comp e.symm.toAddMonoidHom
  refine ⟨hcommK, (hV.isGModuleIso_of_surjective_pi hNK_irr q_add (fun g v ↦ ?_) fun y ↦
    let ⟨x, hx⟩ := hq_surj y.toMul; ⟨e (Additive.ofMul x), by
      change Additive.ofMul (q (e.symm (e (Additive.ofMul x))).toMul) = y
      simpa using congrArg Additive.ofMul hx⟩).symm⟩
  have h1 : e.symm (g • v) = g • e.symm v :=
    e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply])
  change Additive.ofMul (q (e.symm (g • v)).toMul) = g • Additive.ofMul (q (e.symm v).toMul)
  rw [h1]; obtain ⟨x, hx⟩ := Additive.ofMul.surjective (e.symm v)
  rw [← hx]; exact QuotientGroup.induction_on x fun _ ↦ rfl

/-- **Master crown-generator lemma**: if `(K₁, N₁)` is an abelian normal section complemented by
`M` and `G`-isomorphic to `V`, then `C_G(V) ⊓ M ∈ Group.crownGenerators G V`. -/
theorem Subgroup.inf_moduleCentralizer_mem_crownGenerators {K₁ N₁ M : Subgroup G}
    [K₁.Normal] [N₁.Normal] [IsMulCommutative (N₁ ⧸ K₁.subgroupOf N₁)]
    (hK₁M : K₁ ≤ M) (hsup : M ⊔ N₁ = ⊤) (hinf : M ⊓ N₁ = K₁)
    (hiso : IsGModuleIso G (Additive (N₁ ⧸ K₁.subgroupOf N₁)) V) :
    moduleCentralizer G V ⊓ M ∈ crownGenerators G V := by
  let C := moduleCentralizer G V; have hCn : C.Normal := inferInstance
  have hCeq : C = moduleCentralizer G (Additive (N₁ ⧸ K₁.subgroupOf N₁)) :=
    (moduleCentralizer_eq_of_isGModuleIso hiso).symm
  have hN₁C : N₁ ≤ C := by
    rw [hCeq]; intro n hn x; obtain ⟨q, rfl⟩ := Additive.ofMul.surjective x
    refine QuotientGroup.induction_on q fun m ↦ Additive.toMul.injective ?_
    change ((⟨n, hn⟩ * m * ⟨n, hn⟩⁻¹ : N₁) : N₁ ⧸ K₁.subgroupOf N₁) = m
    rw [mk_mul, mk_mul, mk_inv, mul_comm', inv_mul_cancel_left]
  have hCMnorm : (C ⊓ M).Normal := ⟨fun x hx g ↦ by
    obtain ⟨n, hn, m, hm, rfl⟩ :=
      mem_mul_of_sup (A := N₁) (B := M) (x := g) (by rw [sup_comm, hsup]; trivial)
    have hmx : m * x * m⁻¹ ∈ C ⊓ M :=
      ⟨hCn.conj_mem x hx.1 m, M.mul_mem (M.mul_mem hm hx.2) (M.inv_mem hm)⟩
    rw [show n * m * x * (n * m)⁻¹ = n * (m * x * m⁻¹) * n⁻¹ by group]
    refine ⟨hCn.conj_mem _ hmx.1 n, ?_⟩; let y := m * x * m⁻¹
    have h1 := congrArg Additive.toMul
      ((hCeq ▸ hmx.1) (Additive.ofMul ((⟨n, hn⟩ : N₁) : N₁ ⧸ K₁.subgroupOf N₁)))
    change ((MulAut.conjNormal y ⟨n, hn⟩ : N₁) : N₁ ⧸ K₁.subgroupOf N₁) =
      ((⟨n, hn⟩ : N₁) : N₁ ⧸ K₁.subgroupOf N₁) at h1
    have h1' : (y * n * y⁻¹)⁻¹ * n ∈ K₁ := by have := QuotientGroup.eq.mp h1; exact this
    have h2 := ‹K₁.Normal›.conj_mem _ h1' n
    rw [show n * ((y * n * y⁻¹)⁻¹ * n) * n⁻¹ = n * y * n⁻¹ * y⁻¹ by group] at h2
    rw [show n * y * n⁻¹ = (n * y * n⁻¹ * y⁻¹) * y by group]; exact M.mul_mem (hK₁M h2) hmx.2⟩
  have hsup_C : N₁ ⊔ (C ⊓ M) = C := by
    rw [inf_comm, ← sup_inf_of_le_of_normal hN₁C, sup_comm, hsup, top_inf_eq]
  have hinf_C : N₁ ⊓ (C ⊓ M) = K₁ := by rw [← inf_assoc, inf_eq_left.mpr hN₁C, inf_comm, hinf]
  obtain ⟨hcommC, hisoC⟩ := isGModuleIso_quotient_of_sup_inf hN₁C hsup_C hinf_C
  exact ⟨hCMnorm, inf_le_left, hcommC, hisoC.symm.trans hiso, M, inf_le_right,
    eq_top_iff.mpr (hsup ▸ sup_le_sup_left hN₁C M), inf_comm M C⟩

/-- Every complement of an abelian normal $N$ with `Additive N ≃_G V` contains $R_G(V)$. -/
theorem Subgroup.crownKernel_le_of_isComplement' {N M : Subgroup G} [N.Normal] [IsMulCommutative N]
    (hNM : N.IsComplement' M) (hiso : IsGModuleIso G (Additive N) V) : crownKernel G V ≤ M :=
  let ⟨_, hbot⟩ := isGModuleIso_bot_quotient N
  (crownKernel_le_of_mem_crownGenerators (inf_moduleCentralizer_mem_crownGenerators
    (K₁ := ⊥) (N₁ := N) (M := M) bot_le (sup_comm N M ▸ hNM.sup_eq_top)
    (inf_comm N M ▸ disjoint_iff.mp hNM.disjoint) (hbot.symm.trans hiso))).trans inf_le_right

private lemma isGModuleIso_prod_pi (d : ℕ) : IsGModuleIso G ((Fin d → V) × V) (Fin (d + 1) → V) :=
  ⟨{ toFun := fun p ↦ Fin.snoc p.1 p.2, invFun := fun f ↦ (Fin.init f, f (Fin.last d))
     left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (by simp), right_inv := Fin.snoc_init_self
     map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp },
   fun _ ⟨_, _⟩ ↦ by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp⟩

private lemma crownKernel_induction [Finite G] (hV : IsIrreducibleGModule G V)
    (T : Finset (Subgroup G)) (hT : ∀ K ∈ T, K ∈ crownGenerators G V) :
    let C := moduleCentralizer G V; let R := C ⊓ T.inf id
    ∃ (_ : R.Normal) (_ : IsMulCommutative (C ⧸ R.subgroupOf C)) (d : ℕ),
      IsGModuleIso G (Additive (C ⧸ R.subgroupOf C)) (Fin d → V) ∧
      C.map (mk' R) ⊓ frattini (G ⧸ R) = ⊥ := by
  classical
  let C := moduleCentralizer G V
  induction T using Finset.induction_on with
  | empty =>
    have hR : C ⊓ (∅ : Finset (Subgroup G)).inf id = C := by simp
    change ∃ (_ : (C ⊓ (∅ : Finset (Subgroup G)).inf id).Normal) (_ : _), _; rw [hR]
    have : Subsingleton (C ⧸ C.subgroupOf C) := ⟨fun a b ↦ QuotientGroup.induction_on a fun _ ↦
      QuotientGroup.induction_on b fun _ ↦ by rw [QuotientGroup.eq, subgroupOf_self]; trivial⟩
    exact ⟨inferInstance, ⟨⟨fun _ _ ↦ Subsingleton.elim _ _⟩⟩, 0,
      ⟨{ toFun := fun _ i ↦ i.elim0, invFun := fun _ ↦ 0, left_inv := fun _ ↦ Subsingleton.elim _ _
         right_inv := fun _ ↦ funext fun i ↦ i.elim0
         map_add' := fun _ _ ↦ funext fun i ↦ i.elim0 },
       fun _ _ ↦ funext fun i ↦ i.elim0⟩, by rw [map_mk'_self, bot_inf_eq]⟩
  | insert K T _ ih =>
    obtain ⟨hRn, hcommR, d, hisoR, hΦR⟩ := ih fun L hL ↦ hT L (Finset.mem_insert_of_mem hL)
    obtain ⟨hKn, hKC, hcommK, hisoK, M, hKM, hMC, hM_inf_C⟩ := hT K (Finset.mem_insert_self K T)
    let R := C ⊓ T.inf id; have hRC : R ≤ C := inf_le_left
    have hR'_eq : C ⊓ (insert K T).inf id = R ⊓ K := by
      simp only [Finset.inf_insert, id_eq, R]; rw [inf_comm K (T.inf id), ← inf_assoc]
    change ∃ (_ : (C ⊓ (insert K T).inf id).Normal) (_ : _), _; rw [hR'_eq]
    have hKmin : PaperLib.Subgroup.IsMinimalNormal (C.map (mk' K)) :=
      isIrreducibleGModule_quotient_iff_isMinimalNormal_map.mp
        ((IsIrreducibleGModule.congr hisoK.symm).mp hV)
    have hKcomp : ∃ D : Subgroup (G ⧸ K), (C.map (mk' K)).IsComplement' D :=
      ⟨M.map (mk' K), isLocalComplement_top_iff.mp ⟨eq_bot_iff.mpr fun _ hx ↦ by
        obtain ⟨c, hc, rfl⟩ := mem_map.mp hx.1; obtain ⟨m, hm, hmc⟩ := mem_map.mp hx.2
        exact (eq_one_iff c).mpr (hM_inf_C ▸
          ⟨by simpa [mul_assoc] using M.mul_mem hm (hKM (QuotientGroup.eq.mp hmc)), hc⟩),
        by rw [← Subgroup.map_sup, sup_comm, hMC, map_top_of_surjective _ (mk'_surjective K)]⟩⟩
    have : IsMulCommutative (C.map (mk' K)) :=
      (normalSectionEquivMap K C).surjective.isMulCommutative
    have hΦ' := map_inf_frattini_eq_bot_of_inf hΦR
      ((PaperLib.Subgroup.IsMinimalNormal.exists_isComplement'_iff_inf_frattini_eq_bot hKmin).mp
        hKcomp)
    rcases hKmin.eq_bot_or_eq_self inferInstance (map_mono (sup_le hRC hKC)) with hbot | htop
    · rw [inf_eq_left.mpr (le_sup_left.trans (by rwa [Subgroup.map_eq_bot_iff, ker_mk'] at hbot))]
      exact ⟨hRn, hcommR, d, hisoR, hΦR⟩
    · have hsup_eq : R ⊔ K = C := by
        have hc := congrArg (comap (mk' K)) htop
        rwa [comap_map_mk', comap_map_mk', sup_eq_right.mpr le_sup_right,
          sup_eq_right.mpr hKC] at hc
      obtain ⟨hcomm', hiso'⟩ := isGModuleIso_quotient_inf_of_sup_eq hRC hsup_eq
      obtain ⟨e₁, he₁⟩ := hisoR; obtain ⟨e₂, he₂⟩ := hisoK
      exact ⟨normal_inf_normal R K, hcomm', d + 1,
        (hiso'.trans ⟨e₁.prodCongr e₂, fun g ⟨a, b⟩ ↦ Prod.ext (he₁ g a) (he₂ g b)⟩).trans
          (isGModuleIso_prod_pi d), hΦ'⟩

/-- **Gaschütz Crown Theorem (structure and complementation)**: for finite $G$ and finite
irreducible $V$, $C_G(V)/R_G(V) \simeq_G V^{\delta_G(V)}$ is abelian and complemented. -/
theorem Group.crownKernel_isGModuleIso_pi_and_complemented [Finite G] [Finite V]
    (hV : IsIrreducibleGModule G V) :
    let C := moduleCentralizer G V; let R := crownKernel G V
    ∃ (_ : IsMulCommutative (C ⧸ R.subgroupOf C)),
      IsGModuleIso G (Additive (C ⧸ R.subgroupOf C)) (Fin (crownRank G V) → V) ∧
      ∃ D : Subgroup (G ⧸ R), (C.map (mk' R)).IsComplement' D := by
  classical
  let C := moduleCentralizer G V; let T := (crownGenerators G V).toFinite.toFinset
  have hT : ∀ K ∈ T, K ∈ crownGenerators G V := fun _ hK ↦ (Set.Finite.mem_toFinset _).mp hK
  have hR_eq : crownKernel G V = C ⊓ T.inf id := by
    rw [crownKernel_def]; congr 1; rw [Finset.inf_eq_iInf]
    exact le_antisymm (le_iInf fun K ↦ le_iInf fun hKT ↦ sInf_le (hT K hKT))
      (le_sInf fun K hK ↦ iInf_le_of_le K (iInf_le _ ((Set.Finite.mem_toFinset _).mpr hK)))
  have haux : ∀ (R : Subgroup G) [R.Normal], R = C ⊓ T.inf id →
      ∃ (_ : IsMulCommutative (C ⧸ R.subgroupOf C)) (d : ℕ),
        IsGModuleIso G (Additive (C ⧸ R.subgroupOf C)) (Fin d → V) ∧
        C.map (mk' R) ⊓ frattini (G ⧸ R) = ⊥ := by
    rintro R _ rfl; obtain ⟨_, h⟩ := crownKernel_induction hV T hT; exact h
  obtain ⟨hcomm, d, hiso, hΦ⟩ := haux (crownKernel G V) hR_eq
  have hd : crownRank G V = d := by
    have hcard : Nat.card (C ⧸ (crownKernel G V).subgroupOf C) = (Nat.card V) ^ d := by
      rw [Nat.card_congr Additive.ofMul, hiso.natCard_eq, Nat.card_fun, Nat.card_fin]
    have := hV.1; rw [crownRank_def, hcard, Nat.log_pow Finite.one_lt_card]
  have : IsMulCommutative (C.map (mk' (crownKernel G V))) :=
    (normalSectionEquivMap _ _).surjective.isMulCommutative
  exact ⟨hcomm, hd ▸ hiso, PaperLib.Subgroup.exists_isComplement'_of_inf_frattini_eq_bot hΦ⟩

/-- **Gaschütz Crown Theorem (minimality)**: `Group.crownKernel G V` is the smallest normal
`R' ≤ C_G(V)` with `C_G(V)/R'` abelian, $\simeq_G V^d$, and complemented in `G/R'`. -/
theorem Group.crownKernel_le_of_isGModuleIso_pi_of_complemented {R' : Subgroup G} [R'.Normal]
    (hR'C : R' ≤ moduleCentralizer G V)
    [IsMulCommutative (moduleCentralizer G V ⧸ R'.subgroupOf (moduleCentralizer G V))] {d : ℕ}
    (hiso : IsGModuleIso G
      (Additive (moduleCentralizer G V ⧸ R'.subgroupOf (moduleCentralizer G V))) (Fin d → V))
    (hcomp : ∃ M : Subgroup G, R' ≤ M ∧ M ⊔ moduleCentralizer G V = ⊤ ∧
      M ⊓ moduleCentralizer G V = R') : crownKernel G V ≤ R' := by
  let C := moduleCentralizer G V; obtain ⟨e, he⟩ := hiso; obtain ⟨M, _, hMC, hM_inf_C⟩ := hcomp
  intro x hx; have hxC : x ∈ C := crownKernel_le_moduleCentralizer V hx
  have hzero : e (Additive.ofMul ((⟨x, hxC⟩ : C) : C ⧸ R'.subgroupOf C)) = 0 := funext fun i ↦ by
    let πi : C →* Multiplicative V := MonoidHom.mk'
      (fun c ↦ Multiplicative.ofAdd (e (Additive.ofMul (c : C ⧸ R'.subgroupOf C)) i))
      fun a b ↦ by change Multiplicative.ofAdd (e (Additive.ofMul
        ((a : C ⧸ R'.subgroupOf C) * b)) i) = _; rw [ofMul_mul, map_add, Pi.add_apply]; rfl
    let Ki := πi.ker.map C.subtype; have hKi_le_C : Ki ≤ C := map_subtype_le _
    have hR'_le_Ki : R' ≤ Ki := fun r hr ↦ mem_map.mpr ⟨⟨r, hR'C hr⟩, by
      simp [πi, ((eq_one_iff (⟨r, hR'C hr⟩ : C)).mpr hr : (_ : C ⧸ R'.subgroupOf C) = 1)], rfl⟩
    have hKi_norm : Ki.Normal := ⟨fun _ hy g ↦ by
      obtain ⟨c, hc, rfl⟩ := mem_map.mp hy; refine mem_map.mpr ⟨MulAut.conjNormal g c, ?_, rfl⟩
      rw [MonoidHom.mem_ker] at hc ⊢
      change Multiplicative.ofAdd (e (g • Additive.ofMul (c : C ⧸ R'.subgroupOf C)) i) = 1
      rw [he, Pi.smul_apply, Multiplicative.ofAdd.injective hc, smul_zero]; rfl⟩
    have hsurj : Function.Surjective πi := fun v ↦ by
      obtain ⟨q, hq⟩ := e.surjective (Pi.single i v.toAdd)
      obtain ⟨q', rfl⟩ := Additive.ofMul.surjective q; obtain ⟨c, rfl⟩ := mk_surjective q'
      exact ⟨c, by change Multiplicative.ofAdd _ = v; rw [hq, Pi.single_eq_same]; rfl⟩
    have hker_eq : πi.ker = Ki.subgroupOf C := by
      ext c; exact ⟨mem_map_of_mem C.subtype,
        fun hc ↦ let ⟨_, hc', h⟩ := mem_map.mp hc; Subtype.ext h ▸ hc'⟩
    let ei := (quotientMulEquivOfEq hker_eq.symm).trans (quotientKerEquivOfSurjective πi hsurj)
    have hKi_mem : Ki ∈ crownGenerators G V :=
      ⟨hKi_norm, hKi_le_C, ei.symm.surjective.isMulCommutative,
        ⟨⟨⟨fun q ↦ (ei q.toMul).toAdd, fun v ↦ Additive.ofMul (ei.symm (Multiplicative.ofAdd v)),
            fun _ ↦ by simp, fun _ ↦ by simp⟩,
          fun a b ↦ by change (ei (a.toMul * b.toMul)).toAdd = _; rw [map_mul]; rfl⟩,
         fun g q ↦ by
           obtain ⟨q', rfl⟩ := Additive.ofMul.surjective q
           refine QuotientGroup.induction_on q' fun c ↦ ?_
           change (ei (g • (c : C ⧸ Ki.subgroupOf C))).toAdd = _; rw [normalSectionConjAction_mk]
           exact congrFun (he g (Additive.ofMul (c : C ⧸ R'.subgroupOf C))) i⟩,
        Ki ⊔ M, le_sup_left, eq_top_iff.mpr (hMC ▸ sup_le_sup_right le_sup_right C),
        by rw [sup_inf_of_le_of_normal hKi_le_C, hM_inf_C, sup_eq_left.mpr hR'_le_Ki]⟩
    obtain ⟨c, hc, hcx⟩ := mem_map.mp (crownKernel_le_of_mem_crownGenerators hKi_mem hx)
    rw [show c = ⟨x, hxC⟩ from Subtype.ext hcx, MonoidHom.mem_ker] at hc
    exact Multiplicative.ofAdd.injective hc
  exact (eq_one_iff (⟨x, hxC⟩ : C)).mp
    (Additive.ofMul.injective (e.injective (hzero.trans (map_zero e).symm)))
end WithModule

/-! ### Generation across crown kernels, split crowns, and Detomi–Lucchini -/

/-- **Generation across crown kernels**: in a finite solvable group $G$, if $H \le G$ satisfies
$H \sqcup R_G(N/K) = \top$ for every complemented chief factor $(K, N)$, then $H = \top$. -/
theorem Subgroup.eq_top_of_forall_sup_crownKernel_eq_top [Finite G] [Group.IsSolvable G]
    {H : Subgroup G}
    (hgen : ∀ (K N : Subgroup G) [K.Normal] [N.Normal] [IsMulCommutative (N ⧸ K.subgroupOf N)],
      IsComplementedChiefFactor K N → H ⊔ crownKernel G (Additive (N ⧸ K.subgroupOf N)) = ⊤) :
    H = ⊤ := by
  by_contra hH; obtain ⟨M, hM, hHM⟩ := (IsCoatomic.eq_top_or_exists_le_coatom H).resolve_left hH
  let K := M.normalCore; have hKnorm : K.Normal := inferInstance; have hKM := normalCore_le M
  obtain ⟨Abar, hAtom, -⟩ := (eq_bot_or_exists_atom_le (⊤ : PaperLib.NormalSubgroup (G ⧸ K))
    ).resolve_left fun hbot ↦ (lt_of_le_of_lt hKM hM.lt_top).ne (eq_top_iff.mpr fun g _ ↦ by
      have htop : (⊤ : Subgroup (G ⧸ K)) = ⊥ := congrArg PaperLib.NormalSubgroup.toSubgroup hbot
      exact (eq_one_iff g).mp (mem_bot.mp (by rw [← htop]; trivial)))
  let N := Abar.toSubgroup.comap (mk' K); have hNnorm : N.Normal := Abar.isNormal'.comap _
  have hKN : K ≤ N := le_comap_mk' K _
  have hmin : PaperLib.Subgroup.IsMinimalNormal (N.map (mk' K)) := by
    rw [map_comap_eq_self_of_surjective (mk'_surjective K)]
    exact (PaperLib.NormalSubgroup.isAtom_iff _).mp hAtom
  have hstep : PaperLib.NormalSubgroup.IsChiefStep ⟨K, hKnorm⟩ ⟨N, hNnorm⟩ :=
    (PaperLib.NormalSubgroup.isChiefStep_iff_isMinimalNormal_map (M := ⟨K, hKnorm⟩) (N :=
      ⟨N, hNnorm⟩)
      hKN).mpr hmin
  have hN_not_M : ¬ N ≤ M := fun hNM ↦ hstep.lt.ne
    (PaperLib.NormalSubgroup.toSubgroup_injective (le_antisymm hKN (normal_le_normalCore.mpr hNM)))
  have hsup : M ⊔ N = ⊤ := hM.2 _ (lt_of_le_of_ne le_sup_left fun h ↦ hN_not_M (h ▸ le_sup_right))
  have : IsMulCommutative (N.map (mk' K)) := hmin.isMulCommutative_of_isSolvable
  have : IsMulCommutative (N ⧸ K.subgroupOf N) :=
    (normalSectionEquivMap K N).symm.surjective.isMulCommutative
  have hinf : M ⊓ N = K := by
    have hms : N.map (mk' K) ⊔ M.map (mk' K) = ⊤ := by
      rw [← Subgroup.map_sup, sup_comm, hsup, map_top_of_surjective _ (mk'_surjective K)]
    rcases hmin.eq_bot_or_eq_self
        (PaperLib.Subgroup.normal_inf_of_normal_comm_of_sup_eq_top hms) inf_le_left with
      hbot | hself
    · exact le_antisymm (fun _ ⟨hxM, hxN⟩ ↦ (eq_one_iff _).mp (mem_bot.mp
        (hbot ▸ ⟨mem_map_of_mem _ hxN, mem_map_of_mem _ hxM⟩))) (le_inf hKM hKN)
    · have hc := comap_mono (f := mk' K) (inf_eq_left.mp hself)
      rw [comap_map_mk', comap_map_mk', sup_eq_right.mpr hKN, sup_eq_right.mpr hKM] at hc
      exact (hN_not_M hc).elim
  exact hM.1 (eq_top_iff.mpr (hgen K N ⟨hKnorm, hNnorm, hKN, hstep, M, hKM, hsup, hinf⟩ ▸
    sup_le hHM ((crownKernel_le_of_mem_crownGenerators
      (inf_moduleCentralizer_mem_crownGenerators hKM hsup hinf .refl)).trans inf_le_right)))

private lemma isMulCommutative_fittingSubgroup_of_frattini_eq_bot [Finite G]
    (hΦ : frattini G = ⊥) : IsMulCommutative (fittingSubgroup G) := by
  let F := fittingSubgroup G; have hΦF : frattini F = ⊥ := by
    have hle := PaperLib.Subgroup.map_frattini_le_frattini_of_normal F
    rwa [hΦ, le_bot_iff, Subgroup.map_eq_bot_iff, ker_subtype, le_bot_iff] at hle
  refine ⟨⟨fun a b ↦ mul_inv_eq_one.mp (by
    have h1 : ⁅a, b⁆ = 1 := mem_bot.mp (hΦF ▸ mem_iInf.mpr fun M ↦ mem_iInf.mpr fun hM ↦ by
      have : M.Normal := normalizer_eq_top_iff.mp
        (hM.2 _ (Group.normalizerCondition_of_isNilpotent M hM.lt_top))
      obtain ⟨x, hx⟩ : ∃ x : F, x ∉ M := by
        by_contra hall; push Not at hall; exact hM.1 (eq_top_iff.mpr fun x _ ↦ hall x)
      have : IsCyclic (F ⧸ M) := ⟨mk' M x, fun y ↦ by
        let K := (zpowers (mk' M x)).comap (mk' M); obtain ⟨z, rfl⟩ := mk'_surjective M y
        exact (hM.2 K (lt_of_le_of_ne (le_comap_mk' M _) fun h ↦
          hx (h.symm ▸ mem_zpowers (mk' M x))) ▸ trivial : z ∈ K)⟩
      exact (eq_one_iff ⁅a, b⁆).mp (by
        rw [commutatorElement_def, mk_mul, mk_mul, mk_mul, mk_inv, mk_inv,
          mul_comm' (a : F ⧸ M)]; group))
    rw [commutatorElement_def] at h1; simpa [mul_assoc] using h1)⟩⟩

private lemma commutator_eq_bot_of_normal_isNilpotent_isMinimalNormal {P N : Subgroup G}
    [P.Normal] [Group.IsNilpotent P] (hN : PaperLib.Subgroup.IsMinimalNormal N) : ⁅P, N⁆ = ⊥ := by
  have := hN.normal
  rcases hN.eq_bot_or_eq_self (normal_inf_normal P N) inf_le_right with hbot | hself
  · exact le_bot_iff.mp ((commutator_le_inf P N).trans hbot.le)
  · have hZne := Group.IsNilpotent.inf_center_ne_bot_of_normal (H := N.subgroupOf P) fun hbot ↦
      hN.ne_bot (by rw [← map_subgroupOf_eq_of_le (inf_eq_right.mp hself), hbot, Subgroup.map_bot])
    let Z : Subgroup G := (center P).map P.subtype
    have : Z.Normal := ConjAct.normal_of_characteristic_of_normal
    have hNleZ : N ≤ Z := inf_eq_left.mp ((hN.eq_bot_or_eq_self (normal_inf_normal N Z)
      inf_le_left).resolve_left fun hbot ↦ hZne (eq_bot_iff.mpr fun _ ⟨hxN, hxZ⟩ ↦
        Subtype.ext (mem_bot.mp (hbot ▸ ⟨hxN, mem_map_of_mem P.subtype hxZ⟩))))
    rw [commutator_comm, commutator_eq_bot_iff_le_centralizer]
    exact fun _ hn p hp ↦ let ⟨_, hz, h⟩ := mem_map.mp (hNleZ hn)
      h ▸ congrArg Subtype.val (mem_center_iff.mp hz ⟨p, hp⟩)

private lemma eq_sSup_minimalNormal_of_frattini_eq_bot [Finite G] (hΦ : frattini G = ⊥)
    {F : Subgroup G} [F.Normal] [IsMulCommutative F] :
    F = sSup {A : Subgroup G | PaperLib.Subgroup.IsMinimalNormal A ∧ A ≤ F} := by
  let S : Subgroup G := sSup {A : Subgroup G | PaperLib.Subgroup.IsMinimalNormal A ∧ A ≤ F}
  have hSF : S ≤ F := sSup_le fun _ hA ↦ hA.2; have hSnorm : S.Normal := by
    rw [show S = ⨆ A : {A : Subgroup G // PaperLib.Subgroup.IsMinimalNormal A ∧
      A ≤ F}, A.val from sSup_eq_iSup' _]
    have : ∀ A : {A : Subgroup G // PaperLib.Subgroup.IsMinimalNormal A ∧ A ≤ F}, A.val.Normal :=
      fun A ↦ A.property.1.normal
    exact iSup_normal _
  have hSΦ : S ⊓ frattini G = ⊥ := by rw [hΦ, inf_bot_eq]
  obtain ⟨D, hDnorm, hDcomp⟩ :=
    PaperLib.Subgroup.exists_normal_isLocalComplement_of_inf_frattini_eq_bot hSF hSΦ
  by_contra hne
  obtain ⟨A_ns, hAtom, hAle⟩ := (eq_bot_or_exists_atom_le (⟨D, hDnorm⟩ : PaperLib.NormalSubgroup G)
    ).resolve_left fun h ↦ hne (by
      have hD : D = ⊥ := congrArg PaperLib.NormalSubgroup.toSubgroup h
      have h' := hDcomp.sup_eq; rw [hD, sup_bot_eq] at h'; exact h'.symm)
  have hAmin := (PaperLib.NormalSubgroup.isAtom_iff A_ns).mp hAtom; have hAD : A_ns.toSubgroup ≤
    D := hAle
  have hAS : A_ns.toSubgroup ≤ S := le_sSup ⟨hAmin, hAD.trans hDcomp.right_le⟩
  exact hAmin.ne_bot (le_bot_iff.mp ((le_inf hAS hAD).trans hDcomp.inf_eq_bot.le))

/-- **Existence of split crowns in Frattini-free finite solvable groups**: nontrivial finite
solvable $G$ with $\Phi(G) = \bot$ has minimal normal $A$ and nontrivial abelian normal $U$ with
$R_G(A) \sqcup U = C_G(A)$, $R_G(A) \sqcap U = \bot$, and $U \simeq_G A^{\delta_G(A)}$. -/
theorem Group.exists_split_crown_of_frattini_eq_bot [Finite G] [Group.IsSolvable G] [Nontrivial G]
    (hΦ : frattini G = ⊥) :
    ∃ (A U : Subgroup G) (_ : A.Normal) (_ : IsMulCommutative A) (_ : U.Normal)
      (_ : IsMulCommutative U), PaperLib.Subgroup.IsMinimalNormal A ∧ U ≠ ⊥ ∧
      crownKernel G (Additive A) ⊔ U = moduleCentralizer G (Additive A) ∧
      crownKernel G (Additive A) ⊓ U = ⊥ ∧
      IsGModuleIso G (Additive U) (Fin (crownRank G (Additive A)) → Additive A) := by
  let F := fittingSubgroup G; have hFcomm := isMulCommutative_fittingSubgroup_of_frattini_eq_bot hΦ
  have hexA : ∃ (A : Subgroup G) (_ : A.Normal) (_ : IsMulCommutative A),
    PaperLib.Subgroup.IsMinimalNormal A ∧
      A ≤ F ∧ crownKernel G (Additive A) ⊔ F = moduleCentralizer G (Additive A) := by
    by_cases hFtop : F = ⊤
    · obtain ⟨A_ns, hAtom, -⟩ :=
        (eq_bot_or_exists_atom_le (⊤ : PaperLib.NormalSubgroup G)).resolve_left top_ne_bot
      have hAmin := (PaperLib.NormalSubgroup.isAtom_iff A_ns).mp hAtom
      refine ⟨A_ns.toSubgroup, hAmin.normal, hAmin.isMulCommutative_of_isSolvable, hAmin,
        hFtop ▸ le_top, ?_⟩
      rw [hFtop, sup_top_eq, eq_comm, eq_top_iff, moduleCentralizer_additive_eq_centralizer]
      exact fun g _ a _ ↦
        congrArg Subtype.val (mul_comm' (⟨a, hFtop ▸ trivial⟩ : F) ⟨g, hFtop ▸ trivial⟩)
    · have : Nontrivial (G ⧸ F) := not_subsingleton_iff_nontrivial.mp fun _ ↦
        hFtop (eq_top_iff.mpr fun g _ ↦ (eq_one_iff g).mp (Subsingleton.elim _ 1))
      let F₂ := (fittingSubgroup (G ⧸ F)).comap (mk' F)
      have hF₂_not_cent : ¬ F₂ ≤ centralizer (F : Set G) := fun hle ↦
        fittingSubgroup_ne_bot_of_isSolvable (G := G ⧸ F) (by
          rw [← map_comap_eq_self_of_surjective (mk'_surjective F) (fittingSubgroup (G ⧸ F)),
            Subgroup.map_eq_bot_iff, ker_mk']
          exact hle.trans centralizer_fittingSubgroup_le_of_isSolvable)
      obtain ⟨A, hAmin, hAF, hF₂_not_CA⟩ : ∃ A : Subgroup G, PaperLib.Subgroup.IsMinimalNormal A ∧
        A ≤ F ∧
          ¬ F₂ ≤ centralizer (A : Set G) := by
        by_contra hall; push Not at hall; apply hF₂_not_cent
        rw [le_centralizer_iff, eq_sSup_minimalNormal_of_frattini_eq_bot hΦ (F := F)]
        exact sSup_le fun A ⟨hAmin, hAF⟩ ↦ le_centralizer_iff.mp (hall A hAmin hAF)
      have hAn := hAmin.normal; have hAcomm := hAmin.isMulCommutative_of_isSolvable
      refine ⟨A, hAn, hAcomm, hAmin, hAF, ?_⟩
      let C := moduleCentralizer G (Additive A); let R := crownKernel G (Additive A)
      have hFC : F ≤ C := by
        rw [show C = centralizer (A : Set G) from moduleCentralizer_additive_eq_centralizer A]
        exact fun x hx a ha ↦ congrArg Subtype.val (mul_comm' (⟨a, hAF ha⟩ : F) ⟨x, hx⟩)
      by_contra hne; let RF_ns : PaperLib.NormalSubgroup G := ⟨R ⊔ F, inferInstance⟩
      let C_ns : PaperLib.NormalSubgroup G := ⟨C, inferInstance⟩
      have hRF_le_C : R ⊔ F ≤ C := sup_le (crownKernel_le_moduleCentralizer (Additive A)) hFC
      obtain ⟨K_ns, ⟨hRFK, hKC_lt⟩, hK_max⟩ := wellFounded_gt.has_min
        {L : PaperLib.NormalSubgroup G | RF_ns ≤ L ∧ L < C_ns}
        ⟨RF_ns, le_rfl,
          lt_of_le_of_ne hRF_le_C fun h ↦ hne (congrArg PaperLib.NormalSubgroup.toSubgroup h)⟩
      let K := K_ns.toSubgroup; have hKn : K.Normal := K_ns.isNormal'
      have hRFK_sub : R ⊔ F ≤ K := hRFK; have hKC_sub : K ≤ C := hKC_lt.le
      have hstep : PaperLib.NormalSubgroup.IsChiefStep K_ns C_ns :=
        ⟨hKC_lt, fun L hKL hLC ↦ hK_max L ⟨hRFK.trans hKL.le, hLC⟩ hKL⟩
      obtain ⟨_, hisoR, -⟩ :=
        crownKernel_isGModuleIso_pi_and_complemented hAmin.isIrreducibleGModule
      obtain ⟨_, hCK_iso⟩ := isGModuleIso_of_quotient_of_pi hAmin.isIrreducibleGModule
        (le_sup_left.trans hRFK_sub) hKC_sub hstep hisoR
      have hF₂_cent_CK : F₂ ≤ moduleCentralizer G (Additive (C ⧸ K.subgroupOf C)) := by
        let pK := QuotientGroup.map F K (MonoidHom.id G) (le_sup_right.trans hRFK_sub)
        let P := (fittingSubgroup (G ⧸ F)).map pK
        have : Group.IsNilpotent P := nilpotent_of_surjective
          ((pK.comp (fittingSubgroup
              (G ⧸ F)).subtype).codRestrict P fun x ↦ mem_map_of_mem pK x.property)
          (by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)
        have : P.Normal := Normal.map inferInstance pK
          fun q ↦ let ⟨g, hg⟩ := mk'_surjective K q; ⟨mk' F g, hg⟩
        have hcb := commutator_eq_bot_of_normal_isNilpotent_isMinimalNormal (P := P)
          ((PaperLib.NormalSubgroup.isChiefStep_iff_isMinimalNormal_map (M := K_ns) (N := C_ns)
            hKC_sub).mp hstep)
        intro g hg x; obtain ⟨q, rfl⟩ := Additive.ofMul.surjective x
        refine QuotientGroup.induction_on q fun c ↦
          Additive.toMul.injective (QuotientGroup.eq.mpr ?_)
        have hce : ⁅mk' K g, mk' K (c : G)⁆ = 1 := mem_bot.mp
          (hcb ▸ commutator_mem_commutator (mem_map.mpr ⟨mk' F g, hg, rfl⟩)
              (mem_map_of_mem _ c.property))
        exact show (g * (c : G) * g⁻¹)⁻¹ * (c : G) ∈ K from QuotientGroup.eq.mp (mul_inv_eq_one.mp
          (by simpa [commutatorElement_def, map_mul, map_inv, mul_assoc] using hce))
      rw [moduleCentralizer_eq_of_isGModuleIso hCK_iso,
        moduleCentralizer_additive_eq_centralizer A] at hF₂_cent_CK
      exact hF₂_not_CA hF₂_cent_CK
  obtain ⟨A, hAn, hAcomm, hAmin, hAF, hRF_sup⟩ := hexA
  let C := moduleCentralizer G (Additive A); let R := crownKernel G (Additive A)
  have hRF_le : R ⊓ F ≤ F := inf_le_right
  have hRFΦ : (R ⊓ F) ⊓ frattini G = ⊥ := by rw [hΦ, inf_bot_eq]
  obtain ⟨U, hUn, hUcomp⟩ :=
    PaperLib.Subgroup.exists_normal_isLocalComplement_of_inf_frattini_eq_bot hRF_le hRFΦ
  have hUF := hUcomp.right_le; have hUcomm : IsMulCommutative U := isMulCommutative_anti hUF
  have hRU_inf : R ⊓ U = ⊥ := le_bot_iff.mp (hUcomp.inf_eq_bot ▸
    le_inf (le_inf inf_le_left (inf_le_right.trans hUF)) inf_le_right)
  have hRU_sup : R ⊔ U = C := by
    change R ⊔ F = C at hRF_sup; rw [← hRF_sup, ← hUcomp.sup_eq, ← sup_assoc, sup_inf_self]
  have hUne : U ≠ ⊥ := fun hUbot ↦ by
    obtain ⟨M, hAM⟩ :=
      (PaperLib.Subgroup.IsMinimalNormal.exists_isComplement'_iff_not_le_frattini_of_isSolvable
        hAmin).mpr fun hle ↦ hAmin.ne_bot (le_bot_iff.mp (hle.trans hΦ.le))
    have hRC_eq : R = C := by rwa [hUbot, sup_bot_eq] at hRU_sup
    have hAC : A ≤ C := hAF.trans (le_sup_right.trans hRF_sup.le)
    have hAM_le : A ≤ M := (hRC_eq ▸ hAC).trans (crownKernel_le_of_isComplement' hAM .refl)
    exact hAmin.ne_bot (le_bot_iff.mp
      ((le_inf le_rfl hAM_le).trans (disjoint_iff.mp hAM.disjoint).le))
  obtain ⟨_, hisoR, -⟩ := crownKernel_isGModuleIso_pi_and_complemented hAmin.isIrreducibleGModule
  obtain ⟨_, hU_bot_iso⟩ := isGModuleIso_bot_quotient U
  obtain ⟨_, hisoUC⟩ := isGModuleIso_quotient_of_sup_inf (K₁ := ⊥) (N₁ := U) (K₂ := R) (N₂ := C)
    (le_sup_right.trans hRU_sup.le) (sup_comm R U ▸ hRU_sup) (inf_comm R U ▸ hRU_inf)
  exact ⟨A, U, hAn, hAcomm, hUn, hUcomm, hAmin, hUne, hRU_sup, hRU_inf,
    (hU_bot_iso.trans hisoUC).trans hisoR⟩

/-- **Detomi–Lucchini split-crown generation lemma**: if $R_G(A) \sqcup U = C_G(A)$,
$R_G(A) \sqcap U = \bot$, $H \sqcup U = \top$, and $H \sqcup R_G(A) = \top$, then $H = \top$. -/
theorem Subgroup.eq_top_of_sup_crownKernel_and_sup_splitCrown_eq_top [Finite G]
    {A U H : Subgroup G} [A.Normal] [IsMulCommutative A] (hA : PaperLib.Subgroup.IsMinimalNormal A)
      [U.Normal]
    (hRU_sup : crownKernel G (Additive A) ⊔ U = moduleCentralizer G (Additive A))
    (hRU_inf : crownKernel G (Additive A) ⊓ U = ⊥)
    (hHU : H ⊔ U = ⊤) (hHR : H ⊔ crownKernel G (Additive A) = ⊤) : H = ⊤ := by
  let C := moduleCentralizer G (Additive A); let R := crownKernel G (Additive A)
  obtain ⟨_, hisoR, -⟩ := crownKernel_isGModuleIso_pi_and_complemented hA.isIrreducibleGModule
  have hUC : U ≤ C := le_sup_right.trans hRU_sup.le; have hUcomm : IsMulCommutative U :=
    let φ := (mk' (R.subgroupOf C)).comp (inclusion hUC)
    have hinj : Function.Injective φ := (injective_iff_map_eq_one φ).mpr fun u hu ↦
      Subtype.ext (mem_bot.mp (hRU_inf ▸ ⟨(eq_one_iff
          (⟨(u : G), hUC u.property⟩ : C)).mp hu, u.property⟩))
    ⟨⟨fun _ _ ↦ hinj (by rw [map_mul, map_mul, mul_comm'])⟩⟩
  by_contra hH; obtain ⟨M, hM, hHM⟩ := (IsCoatomic.eq_top_or_exists_le_coatom H).resolve_left hH
  have hMU : M ⊔ U = ⊤ := eq_top_iff.mpr (hHU ▸ sup_le_sup_right hHM U)
  have hMR : M ⊔ R = ⊤ := eq_top_iff.mpr (hHR ▸ sup_le_sup_right hHM R)
  have hUM_norm : (U ⊓ M).Normal :=
    PaperLib.Subgroup.normal_inf_of_normal_comm_of_sup_eq_top (sup_comm M U ▸ hMU)
  have hstep : PaperLib.NormalSubgroup.IsChiefStep ⟨U ⊓ M, hUM_norm⟩ ⟨U, inferInstance⟩ :=
    ⟨lt_of_le_of_ne (inf_le_left : U ⊓ M ≤ U) fun h ↦
      hM.1 (by rw [← hMU,
        sup_eq_left.mpr (inf_eq_left.mp (congrArg PaperLib.NormalSubgroup.toSubgroup h))]),
      fun L hKL hLU ↦ by
        have hML : M ⊔ L.toSubgroup = ⊤ := hM.2 _ (lt_of_le_of_ne le_sup_left fun h ↦
          hKL.ne (PaperLib.NormalSubgroup.toSubgroup_injective
            (le_antisymm hKL.le (le_inf hLU.le (h ▸ le_sup_right)))))
        have hmod : L.toSubgroup ⊔ (U ⊓ M) = U := by
          rw [inf_comm, ← sup_inf_of_le_of_normal (A := L.toSubgroup) hLU.le, sup_comm, hML,
            top_inf_eq]
        have hKL' : U ⊓ M ≤ L.toSubgroup := hKL.le
        exact hLU.ne (PaperLib.NormalSubgroup.toSubgroup_injective
          (by rwa [sup_eq_left.mpr hKL'] at hmod))⟩
  obtain ⟨_, hisoUC⟩ := isGModuleIso_quotient_of_sup_inf (K₁ := ⊥) (N₁ := U) (K₂ := R) (N₂ := C)
    hUC (sup_comm R U ▸ hRU_sup) (inf_comm R U ▸ hRU_inf)
  obtain ⟨_, hUK_iso⟩ := isGModuleIso_of_quotient_of_pi hA.isIrreducibleGModule
    bot_le inf_le_left hstep (hisoUC.trans hisoR)
  exact hM.1 (eq_top_iff.mpr (hMR ▸ sup_le le_rfl ((crownKernel_le_of_mem_crownGenerators
    (inf_moduleCentralizer_mem_crownGenerators inf_le_right hMU (inf_comm M U) hUK_iso)).trans
    inf_le_right)))
end CrownTheory

/-! ### Concrete `[Nontrivial]` witnesses on `Equiv.Perm (Fin 3)` and `ZMod 4` -/

section Witnesses
open Group Subgroup
attribute [local instance] Subgroup.conjugationAction

private lemma card_alternatingGroup_fin_three : Nat.card (alternatingGroup (Fin 3)) = 3 := by
  have h := Subgroup.card_mul_index (alternatingGroup (Fin 3))
  rw [alternatingGroup.index_eq_two, Nat.card_eq_fintype_card (α := Equiv.Perm (Fin 3)),
    Fintype.card_perm, Fintype.card_fin] at h
  change Nat.card (alternatingGroup (Fin 3)) * 2 = 6 at h
  omega

/-- Positive witness: `Additive (alternatingGroup (Fin 3))` is an irreducible $S_3$-module. -/
theorem Subgroup.isIrreducibleGModule_alternatingGroup_fin_three :
    have := alternatingGroup.isMulCommutative_of_card_le_three (α := Fin 3) (by simp)
    IsIrreducibleGModule (Equiv.Perm (Fin 3)) (Additive (alternatingGroup (Fin 3))) := by
  have := alternatingGroup.isMulCommutative_of_card_le_three (α := Fin 3) (by simp)
  exact PaperLib.Subgroup.isMinimalNormal_alternatingGroup_fin_three.isIrreducibleGModule

/-- Negative witness: `ZMod 4` with the trivial $S_3$-action is not an irreducible $S_3$-module. -/
theorem Group.not_isIrreducibleGModule_zmod_four :
    let _ : DistribMulAction (Equiv.Perm (Fin 3)) (ZMod 4) :=
      { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl,
        smul_zero := fun _ ↦ rfl, smul_add := fun _ _ _ ↦ rfl }
    ¬ IsIrreducibleGModule (Equiv.Perm (Fin 3)) (ZMod 4) := by
  intro _ h; rcases h.2 (AddSubgroup.zmultiples (2 : ZMod 4)) (fun _ _ hw ↦ hw) with hbot | htop
  · exact absurd (AddSubgroup.mem_bot.mp (hbot ▸ AddSubgroup.mem_zmultiples 2)) (by decide)
  · obtain ⟨k, hk⟩ : (1 : ZMod 4) ∈ AddSubgroup.zmultiples (2 : ZMod 4) := htop ▸ trivial
    have h4 : (2 : ZMod 4) * (2 * (k : ZMod 4)) = 2 := by
      rw [show (2 : ZMod 4) * k = 1 by simpa [mul_comm] using hk, mul_one]
    rw [← mul_assoc, show (2 : ZMod 4) * 2 = 0 by decide, zero_mul] at h4
    exact absurd h4 (by decide)

/-- Witness on $S_3$: $|\mathrm{End}_{S_3}(A_3)| = 3$, $C_{S_3}(A_3) = A_3$, $R_{S_3}(A_3) = \bot$,
and $\delta_{S_3}(A_3) = 1$. -/
theorem Group.crown_witness_alternatingGroup_fin_three :
    have := alternatingGroup.isMulCommutative_of_card_le_three (α := Fin 3) (by simp)
    Nat.card (GEnd (Equiv.Perm (Fin 3)) (Additive (alternatingGroup (Fin 3)))) = 3 ∧
      moduleCentralizer (Equiv.Perm (Fin 3)) (Additive (alternatingGroup (Fin 3))) =
        alternatingGroup (Fin 3) ∧
      crownKernel (Equiv.Perm (Fin 3)) (Additive (alternatingGroup (Fin 3))) = ⊥ ∧
      crownRank (Equiv.Perm (Fin 3)) (Additive (alternatingGroup (Fin 3))) = 1 := by
  have := alternatingGroup.isMulCommutative_of_card_le_three (α := Fin 3) (by simp)
  let G₃ := Equiv.Perm (Fin 3); let A₃ := alternatingGroup (Fin 3)
  have hirr := PaperLib.Subgroup.isMinimalNormal_alternatingGroup_fin_three.isIrreducibleGModule
  have hcardA3 : Nat.card (Additive A₃) = 3 :=
    (Nat.card_congr Additive.ofMul).symm.trans card_alternatingGroup_fin_three
  have hC : moduleCentralizer G₃ (Additive A₃) = A₃ := by
    have : Group.IsSolvable G₃ := solvableRadical_eq_top_iff.mp solvableRadical_perm_fin_three
    rw [moduleCentralizer_additive_eq_centralizer]
    refine le_antisymm ?_ (fun a ha b hb ↦ congrArg Subtype.val (mul_comm' ⟨b, hb⟩ ⟨a, ha⟩))
    change centralizer (alternatingGroup (Fin 3) : Set _) ≤ alternatingGroup (Fin 3)
    rw [← fittingSubgroup_perm_fin_three]; exact centralizer_fittingSubgroup_le_of_isSolvable
  have hR : crownKernel G₃ (Additive A₃) = ⊥ := by
    obtain ⟨M, -, hAM⟩ :=
      PaperLib.Subgroup.exists_isCoatom_and_isComplement'_alternatingGroup_fin_three
    exact le_bot_iff.mp ((le_inf ((crownKernel_le_moduleCentralizer (G := G₃) _).trans hC.le)
      (crownKernel_le_of_isComplement' hAM .refl)).trans (disjoint_iff.mp hAM.disjoint).le)
  refine ⟨by let _ : Field (GEnd G₃ (Additive A₃)) := hirr.gEndField
             have hdvd : Nat.card (GEnd G₃ (Additive A₃)) ∣ 3 := by
               have hfr : 0 < Module.finrank (GEnd G₃ (Additive A₃)) (Additive A₃) := by
                 have := hirr.1; exact Module.finrank_pos
               have hdiv := dvd_pow_self (Nat.card (GEnd G₃ (Additive A₃))) hfr.ne'
               rwa [← hirr.natCard_eq_pow_finrank, hcardA3] at hdiv
             exact (Nat.prime_three.eq_one_or_self_of_dvd _ hdvd).resolve_left
               Finite.one_lt_card.ne',
    hC, hR, by
      rw [crownRank_def, hcardA3, hC, hR, Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq
        (bot_subgroupOf_eq_bot A₃)).trans QuotientGroup.quotientBot).toEquiv,
        card_alternatingGroup_fin_three]; decide⟩

/-- Positive and negative witnesses for `Subgroup.IsComplementedChiefFactor` on $S_3$. -/
theorem Subgroup.isComplementedChiefFactor_witnesses_perm_fin_three :
    IsComplementedChiefFactor (⊥ : Subgroup (Equiv.Perm (Fin 3))) (alternatingGroup (Fin 3)) ∧
      ¬ IsComplementedChiefFactor (⊥ : Subgroup (Equiv.Perm (Fin 3))) ⊤ := by
  refine ⟨?_, fun ⟨_, _, _, hstep,
    _⟩ ↦ PaperLib.NormalSubgroup.not_isChiefStep_bot_top_perm_fin_three hstep⟩
  obtain ⟨M, -, hAM⟩ :=
    PaperLib.Subgroup.exists_isCoatom_and_isComplement'_alternatingGroup_fin_three
  exact ⟨inferInstance, inferInstance, bot_le,
    PaperLib.NormalSubgroup.isChiefStep_bot_alternatingGroup_fin_three, M, bot_le,
    sup_comm _ M ▸ hAM.sup_eq_top, inf_comm _ M ▸ disjoint_iff.mp hAM.disjoint⟩
end Witnesses
