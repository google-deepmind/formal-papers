module

public import PaperLib.RepresentationTheory.BurnsideRing.AdicCompletion
public import TauCeti.CategoryTheory.GrothendieckGroup.Monoidal.Rigid
public import TauCeti.Data.ZMod.MonoidHomEquiv
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.RepresentationRing.Induction

import PaperLib.RepresentationTheory.Induction.Duality
import TauCeti.CategoryTheory.Action.Rigid
import TauCeti.Data.ZMod.Two
import TauCeti.LinearAlgebra.Dual.BaseChange
import TauCeti.RepresentationTheory.Induction.BaseChange
import TauCeti.RepresentationTheory.RepresentationRing.Injective

/-!
# Augmentation, Contragredient Duality, Scalar Extension, and Adic Completion of $R_k(G)$

This module develops virtual dimension, the prime augmentation ideal, contragredient duality,
scalar extension, and $I_k(G)$-adic completion on the representation ring $R_k(G)$
(`TauCeti.repRing k G`) of a monoid or group $G$ over a field $k$:

1. **Virtual dimension and canonical splitting**: $\varepsilon_{k, G} : R_k(G) \to+* \mathbb{Z}$
   (`TauCeti.repRingRank`), prime kernel $I_k(G)$ (`TauCeti.repRingAugIdeal`) generated additively
   by $\widetilde{[V]} = [V] - \dim_k V$ (`TauCeti.repRingReducedOf`), characteristic zero of
   $R_k(G)$, $R_k(G) / I_k(G) \simeq+* \mathbb{Z}$ (`TauCeti.repRingQuotAugIdealRingEquiv`),
   $R_k(G) \simeq+ \mathbb{Z} \times I_k(G)$ (`TauCeti.repRingSplitAugEquiv`), character value at
   $1 \in G$, restriction/induction variance, subsingleton-monoid isomorphism
   (`TauCeti.repRingRankRingEquiv`), and nontriviality of $I_k(G)$ from linear characters.
2. **Contragredient involution (`TauCeti.repRingDual`)**: involutive ring automorphism
   $(-)^* : R_k(G) \simeq+* R_k(G)$ for a group $G$, preserving rank and $I_k(G)$, inverting group
   elements in characters, and commuting with `TauCeti.repRingRes` and `TauCeti.repRingInd`.
3. **Scalar extension (`TauCeti.repRingBaseChange`)**: $\mathrm{bc}_{k'/k} : R_k(G) \to+*
   R_{k'}(G)$, satisfying identity and tower laws, preserving rank and $I_k(G)$, intertwining
   characters via `algebraMap k k'`, commuting with `TauCeti.repRingRes`, `TauCeti.repRingDual`,
   and `TauCeti.repRingInd`, and injective for finite groups in characteristic zero.
4. **$I_k(G)$-adic completion and $C_2$ separation (`TauCeti.repRingAdicCompletion`,
   `TauCeti.toRepRingAdicCompletion`, `TauCeti.repRingAdicCompletionRingEquiv`,
   `TauCeti.repRingZModTwoSignReduced`)**: specialization of `RingHom.AdicCompletion` to
   `TauCeti.repRingRank k G` and explicit computation on
   $C_2 = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$
   over $\mathbb{Q}$ proving $e^2 = -2e$, $I_{\mathbb{Q}}(C_2) = (e)$,
   $I_{\mathbb{Q}}(C_2)^{n+1} = ((-2)^n e)$, and $\ker(j_{\mathbb{Q}, C_2}) = 0$.

## Main declarations

- `TauCeti.repRingRank`, `TauCeti.repRingAugIdeal`, `TauCeti.repRingReducedOf`,
  `TauCeti.instCharZeroRepRing`, `TauCeti.repRingQuotAugIdealRingEquiv`,
  `TauCeti.instIsPrimeRepRingAugIdeal`, `TauCeti.repRingSplitAugEquiv`,
  `TauCeti.repRingRankRingEquiv`
- `TauCeti.repRingDual`, `TauCeti.repRingBaseChange`, `TauCeti.repRingBaseChange_injective`
- `TauCeti.repRingAdicCompletion`, `TauCeti.toRepRingAdicCompletion`,
  `TauCeti.repRingAdicCompletionRingEquiv`, `TauCeti.repRingZModTwoSignChar`,
  `TauCeti.repRingZModTwoSignReduced`, `TauCeti.repRingAugIdeal_zmod_two_eq_span`,
  `TauCeti.repRingAugIdeal_zmod_two_pow_succ`, `TauCeti.ker_toRepRingAdicCompletion_zmod_two`
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory ZeroObject TensorProduct

universe u v v'

namespace TauCeti

/-! ### Virtual dimension, augmentation ideal, and canonical splitting -/

section RankAndAugmentation

variable {k : Type u} {G : Type v} [Field k] [Monoid G]

private theorem finrank_fdRep_biprod (V W : FDRep k G) :
    Module.finrank k (V ⊞ W : FDRep k G) = Module.finrank k V + Module.finrank k W := by
  let f : (V ⊞ W : FDRep k G) →ₗ[k] V × W :=
    LinearMap.prod (biprod.fst : V ⊞ W ⟶ V).hom.hom.hom (biprod.snd : V ⊞ W ⟶ W).hom.hom.hom
  let g : V × W →ₗ[k] (V ⊞ W : FDRep k G) :=
    LinearMap.coprod (biprod.inl : V ⟶ V ⊞ W).hom.hom.hom (biprod.inr : W ⟶ V ⊞ W).hom.hom.hom
  let e : (V ⊞ W : FDRep k G) ≃ₗ[k] V × W :=
    { f with
      invFun := g
      left_inv := fun x ↦
        congrArg (fun t : V ⊞ W ⟶ V ⊞ W ↦ t.hom.hom.hom x) (biprod.total (X := V) (Y := W))
      right_inv := fun p ↦ by
        ext
        · change (biprod.fst : V ⊞ W ⟶ V).hom.hom.hom
              ((biprod.inl : V ⟶ V ⊞ W).hom.hom.hom p.1 +
                (biprod.inr : W ⟶ V ⊞ W).hom.hom.hom p.2) = p.1
          rw [map_add]
          change (biprod.inl ≫ biprod.fst : V ⟶ V).hom.hom.hom p.1 +
            (biprod.inr ≫ biprod.fst : W ⟶ V).hom.hom.hom p.2 = p.1
          rw [biprod.inl_fst, biprod.inr_fst]; exact add_zero p.1
        · change (biprod.snd : V ⊞ W ⟶ W).hom.hom.hom
              ((biprod.inl : V ⟶ V ⊞ W).hom.hom.hom p.1 +
                (biprod.inr : W ⟶ V ⊞ W).hom.hom.hom p.2) = p.2
          rw [map_add]
          change (biprod.inl ≫ biprod.snd : V ⟶ W).hom.hom.hom p.1 +
            (biprod.inr ≫ biprod.snd : W ⟶ W).hom.hom.hom p.2 = p.2
          rw [biprod.inl_snd, biprod.inr_snd]; exact zero_add p.2 }
  rw [e.finrank_eq, Module.finrank_prod]

variable (k G) in
private noncomputable def finrankInvariant : SplitK0.AdditiveInvariant (FDRep k G) ℤ where
  obj V := (Module.finrank k V : ℤ)
  map_iso _ _ i := congrArg Nat.cast (FDRep.isoToLinearEquiv i).finrank_eq
  map_biprod V W := by rw [finrank_fdRep_biprod, Nat.cast_add]

variable (k G) in
/-- Virtual-dimension ring homomorphism $\varepsilon_{k, G} : R_k(G) \to+* \mathbb{Z}$ sending
$[V] \mapsto \dim_k V$. -/
noncomputable def repRingRank : repRing k G →+* ℤ :=
  SplitK0.liftRingHom (finrankInvariant k G) (congrArg Nat.cast (Module.finrank_self k))
    fun V W ↦ by
      change (Module.finrank k (V ⊗ W : FDRep k G) : ℤ) =
        (Module.finrank k V : ℤ) * (Module.finrank k W : ℤ)
      rw [← Nat.cast_mul]; exact congrArg Nat.cast Module.finrank_tensorProduct

/-- `TauCeti.repRingRank` evaluates on an object class $[V]$ to $\dim_k V$. -/
@[simp, grind =] theorem repRingRank_of (V : FDRep k G) :
    repRingRank k G (SplitK0.of V) = (Module.finrank k V : ℤ) := SplitK0.liftRingHom_of _ _ _ V

/-- `TauCeti.repRingRank` is the unique ring homomorphism sending every $[V]$ to $\dim_k V$. -/
theorem repRingRank_unique (f : repRing k G →+* ℤ)
    (hf : ∀ V : FDRep k G, f (SplitK0.of V) = (Module.finrank k V : ℤ)) :
    f = repRingRank k G := SplitK0.ringHom_ext fun V ↦ by rw [hf, repRingRank_of]

variable (k G) in
/-- Augmentation ideal $I_k(G) := \ker(\varepsilon_{k, G}) \trianglelefteq R_k(G)$. -/
@[expose]
noncomputable def repRingAugIdeal : Ideal (repRing k G) := RingHom.ker (repRingRank k G)

variable (k G) in
/-- Unfolding `TauCeti.repRingAugIdeal` as the kernel of `TauCeti.repRingRank`. -/
lemma repRingAugIdeal_def : repRingAugIdeal k G = RingHom.ker (repRingRank k G) := rfl

/-- Membership in `TauCeti.repRingAugIdeal` is vanishing virtual dimension. -/
@[simp, grind =] theorem mem_repRingAugIdeal_iff {x : repRing k G} :
    x ∈ repRingAugIdeal k G ↔ repRingRank k G x = 0 := RingHom.mem_ker

/-- The reduced virtual class $\widetilde{[V]} := [V] - (\dim_k V) \cdot 1 \in R_k(G)$. -/
noncomputable def repRingReducedOf (V : FDRep k G) : repRing k G :=
  SplitK0.of V - (Module.finrank k V : repRing k G)

/-- Unfolding `TauCeti.repRingReducedOf`. -/
lemma repRingReducedOf_def (V : FDRep k G) :
    repRingReducedOf V = SplitK0.of V - (Module.finrank k V : repRing k G) := (rfl)

/-- Every reduced virtual class $\widetilde{[V]}$ has virtual dimension zero. -/
@[simp, grind =] theorem repRingRank_repRingReducedOf (V : FDRep k G) :
    repRingRank k G (repRingReducedOf V) = 0 := by
  rw [repRingReducedOf_def, map_sub, repRingRank_of, map_natCast, sub_self]

/-- Every reduced virtual class $\widetilde{[V]}$ belongs to the augmentation ideal $I_k(G)$. -/
theorem repRingReducedOf_mem_repRingAugIdeal (V : FDRep k G) :
    repRingReducedOf V ∈ repRingAugIdeal k G :=
  mem_repRingAugIdeal_iff.mpr (repRingRank_repRingReducedOf V)

/-- Every $x \in I_k(G)$ is $[V] - [W] = \widetilde{[V]} - \widetilde{[W]}$ with $\dim_k V =
\dim_k W$. -/
theorem exists_eq_sub_of_mem_repRingAugIdeal {x : repRing k G} (hx : x ∈ repRingAugIdeal k G) :
    ∃ V W : FDRep k G, Module.finrank k V = Module.finrank k W ∧
      x = SplitK0.of V - SplitK0.of W ∧ x = repRingReducedOf V - repRingReducedOf W := by
  obtain ⟨V, W, hVW⟩ := SplitK0.exists_eq_sub x
  have hrank : Module.finrank k V = Module.finrank k W := by
    have h0 := mem_repRingAugIdeal_iff.mp hx
    rw [hVW, map_sub, repRingRank_of, repRingRank_of, sub_eq_zero] at h0
    exact Int.ofNat.inj h0
  refine ⟨V, W, hrank, hVW, ?_⟩
  rw [repRingReducedOf_def, repRingReducedOf_def, hrank, hVW]; ring

variable (k G) in
/-- $I_k(G)$ is generated additively by the reduced classes $\widetilde{[V]}$. -/
theorem closure_range_repRingReducedOf :
    AddSubgroup.closure (Set.range (repRingReducedOf (k := k) (G := G))) =
      (repRingAugIdeal k G).toAddSubgroup := by
  apply le_antisymm
  · rw [AddSubgroup.closure_le]
    rintro _ ⟨V, rfl⟩; exact repRingReducedOf_mem_repRingAugIdeal V
  · intro x hx
    obtain ⟨V, W, -, -, rfl⟩ := exists_eq_sub_of_mem_repRingAugIdeal hx
    exact sub_mem (AddSubgroup.subset_closure ⟨V, rfl⟩) (AddSubgroup.subset_closure ⟨W, rfl⟩)

/-- `TauCeti.repRingRank` splits the canonical integer cast $\mathbb{Z} \to R_k(G)$. -/
theorem repRingRank_intCast (n : ℤ) : repRingRank k G (n : repRing k G) = n :=
  map_intCast (repRingRank k G) n

variable (k G) in
/-- Composing `TauCeti.repRingRank` with the integer cast into `repRing k G` is the identity. -/
@[simp] theorem repRingRank_comp_intCastRingHom :
    (repRingRank k G).comp (Int.castRingHom (repRing k G)) = RingHom.id ℤ := by ext n; simp

variable (k G) in
/-- The virtual-dimension homomorphism $\varepsilon_{k, G} : R_k(G) \to+* \mathbb{Z}$ is
surjective. -/
theorem repRingRank_surjective : Function.Surjective (repRingRank k G) :=
  fun n ↦ ⟨(n : repRing k G), repRingRank_intCast n⟩

variable (k G) in
/-- The canonical ring homomorphism $\iota_{\mathbb{Z}} : \mathbb{Z} \to+* R_k(G)$ is injective. -/
theorem intCastRingHom_repRing_injective : Function.Injective (Int.castRingHom (repRing k G)) :=
  Function.LeftInverse.injective (g := repRingRank k G) repRingRank_intCast

variable (k G) in
/-- For every field $k$ and monoid $G$, the representation ring $R_k(G)$ has characteristic zero. -/
instance instCharZeroRepRing : CharZero (repRing k G) where
  cast_injective m n h := Int.ofNat.inj <|
    intCastRingHom_repRing_injective k G (by simpa using h)

variable (k G) in
/-- Canonical ring isomorphism $R_k(G) / I_k(G) \simeq+* \mathbb{Z}$ with inverse $n \mapsto
\overline{n}$. -/
noncomputable def repRingQuotAugIdealRingEquiv : (repRing k G ⧸ repRingAugIdeal k G) ≃+* ℤ :=
  { Ideal.Quotient.lift (repRingAugIdeal k G) (repRingRank k G)
      (fun _ hx ↦ mem_repRingAugIdeal_iff.mp hx) with
    invFun := fun n ↦ Ideal.Quotient.mk (repRingAugIdeal k G) (n : repRing k G)
    left_inv := fun q ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      change Ideal.Quotient.mk (repRingAugIdeal k G) (repRingRank k G x : repRing k G) =
        Ideal.Quotient.mk (repRingAugIdeal k G) x
      rw [Ideal.Quotient.eq, mem_repRingAugIdeal_iff]; simp
    right_inv := fun n ↦ by simp }

/-- Evaluation of `repRingQuotAugIdealRingEquiv` on a quotient coset equals `repRingRank`. -/
@[simp, grind =] theorem repRingQuotAugIdealRingEquiv_apply_mk (x : repRing k G) :
    repRingQuotAugIdealRingEquiv k G (Ideal.Quotient.mk (repRingAugIdeal k G) x) =
      repRingRank k G x := (rfl)

/-- The inverse of `repRingQuotAugIdealRingEquiv` maps $n \in \mathbb{Z}$ to its coset
$\overline{n}$. -/
@[grind =] theorem repRingQuotAugIdealRingEquiv_symm_apply (n : ℤ) :
    (repRingQuotAugIdealRingEquiv k G).symm n =
      Ideal.Quotient.mk (repRingAugIdeal k G) (n : repRing k G) := (rfl)

variable (k G) in
/-- The augmentation ideal $I_k(G)$ is prime since $R_k(G) / I_k(G) \cong \mathbb{Z}$. -/
instance instIsPrimeRepRingAugIdeal : (repRingAugIdeal k G).IsPrime := by
  rw [← Ideal.Quotient.isDomain_iff_prime]
  exact (repRingQuotAugIdealRingEquiv k G).toMulEquiv.isDomain ℤ

variable (k G) in
/-- The augmentation ideal $I_k(G)$ is a proper ideal of $R_k(G)$. -/
theorem repRingAugIdeal_ne_top : repRingAugIdeal k G ≠ ⊤ := Ideal.IsPrime.ne_top inferInstance

variable (k G) in
/-- Additive splitting $R_k(G) \simeq+ \mathbb{Z} \times I_k(G)$, $x \mapsto (\varepsilon(x), x -
\varepsilon(x))$. -/
noncomputable def repRingSplitAugEquiv : repRing k G ≃+ ℤ × repRingAugIdeal k G where
  toFun x := (repRingRank k G x, ⟨x - (repRingRank k G x : repRing k G), by
    rw [mem_repRingAugIdeal_iff]; simp⟩)
  invFun p := (p.1 : repRing k G) + p.2.val
  left_inv x := by simp
  right_inv p := by ext <;> simp [mem_repRingAugIdeal_iff.mp p.2.property]
  map_add' x y := by
    ext
    · simp
    · simp only [Prod.mk_add_mk, AddMemClass.mk_add_mk, map_add, Int.cast_add]; ring

/-- Forward action of `repRingSplitAugEquiv`, sending
$x \mapsto (\varepsilon(x), x - \varepsilon(x))$. -/
@[simp, grind =] theorem repRingSplitAugEquiv_apply (x : repRing k G) : repRingSplitAugEquiv k G x =
      (repRingRank k G x, ⟨x - (repRingRank k G x : repRing k G), by
        rw [mem_repRingAugIdeal_iff]; simp⟩) := (rfl)

/-- Inverse action of `repRingSplitAugEquiv` sending $(n, y) \mapsto n + y$. -/
@[simp, grind =] theorem repRingSplitAugEquiv_symm_apply (p : ℤ × repRingAugIdeal k G) :
    (repRingSplitAugEquiv k G).symm p = (p.1 : repRing k G) + p.2.val := (rfl)

/-- Evaluating $\chi_{k, G}(x)$ at $1 \in G$ recovers $(\varepsilon_{k, G}(x) : k)$. -/
@[simp, grind =] theorem repRingCharacter_apply_one (x : repRing k G) :
    repRingCharacter k G x 1 = (repRingRank k G x : k) := by
  have h : (Pi.evalRingHom (fun _ : G ↦ k) 1).comp (repRingCharacter k G) =
      (Int.castRingHom k).comp (repRingRank k G) :=
    SplitK0.ringHom_ext fun V ↦ by simp [FDRep.char_one]
  exact DFunLike.congr_fun h x

/-- Virtual dimension is invariant under restriction along $\varphi : G \to* H$. -/
@[simp, grind =]
theorem repRingRank_repRingRes {H : Type v'} [Monoid H] (φ : G →* H) (y : repRing k H) :
    repRingRank k G (repRingRes k φ y) = repRingRank k H y := by
  have h : (repRingRank k G).comp (repRingRes k φ) = repRingRank k H :=
    SplitK0.ringHom_ext fun V ↦ by simp; rfl
  exact DFunLike.congr_fun h y

/-- Restricting a virtual representation preserves and reflects membership in $I_k(-)$. -/
@[grind =] theorem mem_repRingAugIdeal_repRingRes_iff {H : Type v'} [Monoid H] (φ : G →* H)
    {y : repRing k H} :
    repRingRes k φ y ∈ repRingAugIdeal k G ↔ y ∈ repRingAugIdeal k H := by
  rw [mem_repRingAugIdeal_iff, mem_repRingAugIdeal_iff, repRingRank_repRingRes]

/-- Restriction maps $I_k(H)$ into $I_k(G)$: $\mathrm{Ideal.map}\,\mathrm{Res}_\varphi\,I_k(H) \le
I_k(G)$. -/
theorem _root_.Ideal.map_repRingRes_repRingAugIdeal_le {H : Type v'} [Monoid H] (φ : G →* H) :
    Ideal.map (repRingRes k φ) (repRingAugIdeal k H) ≤ repRingAugIdeal k G := by
  rw [Ideal.map_le_iff_le_comap]
  exact fun _ hy ↦ (mem_repRingAugIdeal_repRingRes_iff φ).mpr hy

private noncomputable def trivialPowerFDRep : ℕ → FDRep k G
  | 0 => 0
  | n + 1 => trivialPowerFDRep n ⊞ 𝟙_ (FDRep k G)

private theorem finrank_trivialPowerFDRep (n : ℕ) :
    Module.finrank k (trivialPowerFDRep (k := k) (G := G) n) = n := by
  induction n with
  | zero =>
    rw [trivialPowerFDRep]
    have : Subsingleton ((0 : FDRep k G).V) := ⟨fun x y ↦ by
      have hx := congrArg (fun f : (0 : FDRep k G) ⟶ 0 ↦ f.hom.hom.hom x)
        ((isZero_zero (FDRep k G)).eq_of_src (𝟙 (0 : FDRep k G)) 0)
      have hy := congrArg (fun f : (0 : FDRep k G) ⟶ 0 ↦ f.hom.hom.hom y)
        ((isZero_zero (FDRep k G)).eq_of_src (𝟙 (0 : FDRep k G)) 0)
      exact hx.trans hy.symm⟩
    exact Module.finrank_zero_of_subsingleton
  | succ n ih =>
    rw [trivialPowerFDRep, finrank_fdRep_biprod, ih]
    exact congrArg (n + ·) (Module.finrank_self k)

private theorem of_trivialPowerFDRep (n : ℕ) :
    SplitK0.of (trivialPowerFDRep (k := k) (G := G) n) = (n : repRing k G) := by
  induction n with
  | zero => simp [trivialPowerFDRep]
  | succ n ih =>
    rw [trivialPowerFDRep, SplitK0.of_biprod, ih, ← SplitK0.one_def, Nat.cast_add, Nat.cast_one]

private theorem of_eq_finrank_cast_of_subsingleton [Subsingleton G] (V : FDRep k G) :
    SplitK0.of V = (Module.finrank k V : repRing k G) := by
  set n := Module.finrank k V
  let e : V ≃ₗ[k] trivialPowerFDRep (k := k) (G := G) n :=
    LinearEquiv.ofFinrankEq V (trivialPowerFDRep n) (finrank_trivialPowerFDRep n).symm
  have iso : V ≅ trivialPowerFDRep (k := k) (G := G) n :=
    e.toFDRepIso fun g v ↦ by rw [Subsingleton.elim g 1, map_one, map_one]; rfl
  rw [SplitK0.of_congr iso, of_trivialPowerFDRep]

variable (k G) in
/-- For subsingleton $G$, `TauCeti.repRingRank` gives a ring isomorphism $R_k(G) \simeq+*
\mathbb{Z}$. -/
noncomputable def repRingRankRingEquiv [Subsingleton G] : repRing k G ≃+* ℤ :=
  { repRingRank k G with
    invFun := Int.castRingHom (repRing k G)
    left_inv := fun x ↦ DFunLike.congr_fun (SplitK0.ringHom_ext fun V ↦ by
      simp [of_eq_finrank_cast_of_subsingleton V] :
      (Int.castRingHom (repRing k G)).comp (repRingRank k G) = RingHom.id (repRing k G)) x
    right_inv := repRingRank_intCast }

/-- For subsingleton $G$, `repRingRankRingEquiv` evaluates via `repRingRank`. -/
@[simp, grind =] theorem repRingRankRingEquiv_apply [Subsingleton G] (x : repRing k G) :
    repRingRankRingEquiv k G x = repRingRank k G x := (rfl)

/-- For subsingleton $G$, `(repRingRankRingEquiv k G).symm` casts $n \in \mathbb{Z}$ to
`repRing k G`. -/
@[grind =] theorem repRingRankRingEquiv_symm_apply [Subsingleton G] (n : ℤ) :
    (repRingRankRingEquiv k G).symm n = (n : repRing k G) := (rfl)

variable (k G) in
/-- For any subsingleton monoid $G$, the augmentation ideal $I_k(G)$ vanishes. -/
@[simp]
theorem repRingAugIdeal_eq_bot_of_subsingleton [Subsingleton G] : repRingAugIdeal k G = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  exact (repRingRankRingEquiv k G).injective (by simpa using mem_repRingAugIdeal_iff.mp hx)

/-- Reduced class of a linear character representation `[k_χ] - 1`. -/
@[simp] theorem repRingReducedOf_ofLinearCharacter (χ : G →* kˣ) :
    repRingReducedOf (FDRep.ofLinearCharacter χ) = SplitK0.of (FDRep.ofLinearCharacter χ) - 1 := by
  rw [repRingReducedOf_def, FDRep.finrank_ofLinearCharacter, Nat.cast_one]

/-- For every multiplicative character $\chi : G \to* k^\times$, $[k_\chi] - 1 \in I_k(G)$. -/
theorem ofLinearCharacter_sub_one_mem_repRingAugIdeal (χ : G →* kˣ) :
    SplitK0.of (FDRep.ofLinearCharacter χ) - 1 ∈ repRingAugIdeal k G := by
  rw [← repRingReducedOf_ofLinearCharacter]
  exact repRingReducedOf_mem_repRingAugIdeal (FDRep.ofLinearCharacter χ)

/-- For any nontrivial character $\chi : G \to* k^\times$, $[k_\chi] - 1 \ne 0$ in $R_k(G)$. -/
theorem ofLinearCharacter_sub_one_ne_zero {χ : G →* kˣ} (hχ : χ ≠ 1) :
    SplitK0.of (FDRep.ofLinearCharacter χ) - 1 ≠ 0 := by
  obtain ⟨g, hg⟩ := DFunLike.ne_iff.mp hχ
  intro h0
  have hchar := congrArg (fun x ↦ repRingCharacter k G x g) h0
  simp only [map_sub, repRingCharacter_of, FDRep.char_ofLinearCharacter, map_one, Pi.sub_apply,
    Pi.one_apply, map_zero, Pi.zero_apply, sub_eq_zero] at hchar
  exact hg (Units.ext hchar)

/-- Whenever $G$ admits a nontrivial character $\chi : G \to* k^\times$, $I_k(G) \ne \bot$. -/
theorem repRingAugIdeal_ne_bot_of_linearCharacter_ne_one {χ : G →* kˣ} (hχ : χ ≠ 1) :
    repRingAugIdeal k G ≠ ⊥ := by
  intro hbot
  have hmem := ofLinearCharacter_sub_one_mem_repRingAugIdeal χ
  rw [hbot, Ideal.mem_bot] at hmem
  exact ofLinearCharacter_sub_one_ne_zero hχ hmem

end RankAndAugmentation

/-! ### Induction rank variance and contragredient ring automorphism -/

section GroupAugmentationAndDual

variable {k : Type u} {G : Type v} [Field k] [Group G]

/-- Induction from a finite-index subgroup $S \le G$ multiplies virtual dimension by $[G : S]$. -/
@[simp, grind =] theorem repRingRank_repRingInd (S : Subgroup G) [S.FiniteIndex] (z : repRing k S) :
    repRingRank k G (repRingInd k S z) = (S.index : ℤ) * repRingRank k S z := by
  have h : (repRingRank k G).toAddMonoidHom.comp (repRingInd k S) =
      (AddMonoidHom.mulLeft (S.index : ℤ)).comp (repRingRank k S).toAddMonoidHom :=
    SplitK0.hom_ext fun A ↦ by simp [finrank_indFDRep, Nat.cast_mul]
  exact DFunLike.congr_fun h z

/-- Induction from a finite-index subgroup $S \le G$ maps $I_k(S)$ into $I_k(G)$. -/
theorem repRingInd_mem_repRingAugIdeal (S : Subgroup G) [S.FiniteIndex]
    {z : repRing k S} (hz : z ∈ repRingAugIdeal k S) :
    repRingInd k S z ∈ repRingAugIdeal k G := by
  rw [mem_repRingAugIdeal_iff] at hz ⊢
  rw [repRingRank_repRingInd, hz, mul_zero]

variable (k G) in
private theorem dual_involutive :
    Function.Involutive (SplitK0.dual : repRing k G →+ repRing k G) := fun x ↦
  DFunLike.congr_fun (SplitK0.hom_ext fun V ↦ by
    simp only [AddMonoidHom.comp_apply, SplitK0.dual_of, AddMonoidHom.id_apply]
    exact SplitK0.of_congr (drinfeldIso V).symm :
    (SplitK0.dual : repRing k G →+ repRing k G).comp SplitK0.dual = AddMonoidHom.id _) x

variable (k G) in
/-- Contragredient ring automorphism $(-)^* : R_k(G) \simeq+* R_k(G)$ sending $[V] \mapsto
[V^{\vee}]$. -/
noncomputable def repRingDual : repRing k G ≃+* repRing k G where
  toFun := SplitK0.dual
  invFun := SplitK0.dual
  left_inv := dual_involutive k G
  right_inv := dual_involutive k G
  map_mul' x y := (SplitK0.dual_mul x y).trans (mul_comm _ _)
  map_add' := map_add SplitK0.dual

variable (k G) in
/-- View the contragredient ring automorphism `TauCeti.repRingDual k G` as the underlying
additive automorphism `SplitK0.dual`. -/
lemma coe_repRingDual_toAddMonoidHom :
    (repRingDual k G : repRing k G →+ repRing k G) = SplitK0.dual := (rfl)

/-- `TauCeti.repRingDual` sends $[V]$ to the class of its categorical right dual $V^{\vee}$. -/
@[simp, grind =] theorem repRingDual_of (V : FDRep k G) :
    repRingDual k G (SplitK0.of V) = SplitK0.of Vᘁ := SplitK0.dual_of V

/-- `TauCeti.repRingDual` sends $[V]$ to `SplitK0.of (FDRep.of (Representation.dual V.ρ))`. -/
theorem repRingDual_of_eq_of_dual (V : FDRep k G) :
    repRingDual k G (SplitK0.of V) = SplitK0.of (FDRep.of (Representation.dual V.ρ)) := by
  rw [repRingDual_of]; exact SplitK0.of_congr (FDRep.rightDualIsoOfDual V)

variable (k G) in
/-- `TauCeti.repRingDual` is self-inverse as a ring equivalence. -/
@[simp, grind =] theorem repRingDual_symm_eq : (repRingDual k G).symm = repRingDual k G := (rfl)

/-- Contragredient duality on $R_k(G)$ is an involution: $(x^*)^* = x$. -/
@[simp, grind =] theorem repRingDual_apply_repRingDual (x : repRing k G) :
    repRingDual k G (repRingDual k G x) = x := dual_involutive k G x

/-- Contragredient duality preserves virtual dimension: $\varepsilon_{k, G}(x^*) = \varepsilon_{k,
G}(x)$. -/
@[simp, grind =] theorem repRingRank_repRingDual (x : repRing k G) :
    repRingRank k G (repRingDual k G x) = repRingRank k G x := by
  have h : (repRingRank k G).comp (repRingDual k G).toRingHom = repRingRank k G :=
    SplitK0.ringHom_ext fun V ↦ by
      rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        repRingDual_of_eq_of_dual, repRingRank_of, repRingRank_of]
      exact congrArg Nat.cast Subspace.dual_finrank_eq
  exact DFunLike.congr_fun h x

/-- Contragredient duality preserves and reflects membership in $I_k(G)$. -/
@[grind =] theorem mem_repRingAugIdeal_repRingDual_iff {x : repRing k G} :
    repRingDual k G x ∈ repRingAugIdeal k G ↔ x ∈ repRingAugIdeal k G := by
  rw [mem_repRingAugIdeal_iff, mem_repRingAugIdeal_iff, repRingRank_repRingDual]

variable (k G) in
/-- The augmentation ideal $I_k(G)$ is stable under `TauCeti.repRingDual`: $(I_k(G))^* = I_k(G)$. -/
@[simp] theorem map_repRingDual_repRingAugIdeal :
    Ideal.map (repRingDual k G : repRing k G →+* repRing k G) (repRingAugIdeal k G) =
      repRingAugIdeal k G := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    exact fun _ hx ↦ mem_repRingAugIdeal_repRingDual_iff.mpr hx
  · intro x hx
    rw [← repRingDual_apply_repRingDual x]
    exact Ideal.mem_map_of_mem _ (mem_repRingAugIdeal_repRingDual_iff.mpr hx)

/-- Character of a dual virtual class: $\chi_{k, G}(x^*)(g) = \chi_{k, G}(x)(g^{-1})$. -/
@[simp, grind =] theorem repRingCharacter_repRingDual_apply (x : repRing k G) (g : G) :
    repRingCharacter k G (repRingDual k G x) g = repRingCharacter k G x g⁻¹ := by
  induction x using SplitK0.induction_on with
  | zero => simp
  | of V =>
    rw [repRingDual_of_eq_of_dual, repRingCharacter_of, repRingCharacter_of, FDRep.character_of,
      Representation.char_dual, FDRep.character_ρ]
  | add a b ha hb => simp [ha, hb]
  | neg a ha => simp [ha]

/-- Contragredient duality commutes with restriction along any $\varphi : G \to* H$. -/
@[simp] theorem repRingRes_repRingDual {H : Type v'} [Group H] (φ : G →* H) (y : repRing k H) :
    repRingRes k φ (repRingDual k H y) = repRingDual k G (repRingRes k φ y) := by
  have h : (repRingRes k φ).comp (repRingDual k H).toRingHom =
      (repRingDual k G).toRingHom.comp (repRingRes k φ) :=
    SplitK0.ringHom_ext fun V ↦ by
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        repRingDual_of_eq_of_dual, repRingRes_of]
      have h1 : (Action.res (FGModuleCat.{u} k) φ).obj (FDRep.of (Representation.dual V.ρ)) =
          FDRep.of (Representation.dual (V.ρ.comp φ)) := by
        rw [← FDRep.of_ρ_eq_self
          ((Action.res (FGModuleCat.{u} k) φ).obj (FDRep.of (Representation.dual V.ρ)))]
        exact congrArg FDRep.of (Representation.dual_comp V.ρ φ).symm
      rw [h1]; rfl
  exact DFunLike.congr_fun h y

/-- Contragredient duality commutes with induction from any finite-index subgroup $S \le G$. -/
@[simp] theorem repRingInd_repRingDual (S : Subgroup G) [S.FiniteIndex] (z : repRing k S) :
    repRingInd k S (repRingDual k S z) = repRingDual k G (repRingInd k S z) := by
  have h : (repRingInd k S).comp (repRingDual k S).toAddMonoidHom =
      (repRingDual k G).toAddMonoidHom.comp (repRingInd k S) :=
    SplitK0.hom_ext fun A ↦ by
      change repRingInd k S (repRingDual k S (SplitK0.of A)) =
        repRingDual k G (repRingInd k S (SplitK0.of A))
      rw [repRingDual_of_eq_of_dual, repRingInd_of, repRingInd_of, repRingDual_of_eq_of_dual]
      exact SplitK0.of_congr (FDRep.dualIndFDRepIso S A).symm
  exact DFunLike.congr_fun h z

end GroupAugmentationAndDual

/-! ### Scalar extension ring homomorphism -/

section BaseChange

variable {k : Type u} (k' : Type u) [Field k] [Field k'] [Algebra k k']

private noncomputable def baseChangeInvariant {G : Type v} [Monoid G] :
    SplitK0.AdditiveInvariant (FDRep k G) (repRing k' G) where
  obj V := SplitK0.of (FDRep.of (Representation.baseChange k' V.ρ))
  map_iso _ _ i := SplitK0.of_congr ((baseChangeFDRep k').mapIso i)
  map_biprod X Y := by
    simpa only [map_add, SplitK0.map_of, baseChangeFDRep_obj] using
      congrArg (SplitK0.map (baseChangeFDRep (k := k) k' (G := G))) (SplitK0.of_biprod X Y)

/-- Scalar extension ring homomorphism $R_k(G) \to+* R_{k'}(G)$ sending $[V] \mapsto [k' \otimes_k
V]$. -/
noncomputable def repRingBaseChange {G : Type v} [Monoid G] : repRing k G →+* repRing k' G :=
  SplitK0.liftRingHom (baseChangeInvariant k')
    (by
      change SplitK0.of (FDRep.of (Representation.baseChange k' (𝟙_ (FDRep k G)).ρ)) = 1
      rw [SplitK0.one_def]; exact SplitK0.of_congr (baseChangeFDRepUnitIso k'))
    (fun X Y ↦ by
      change SplitK0.of (FDRep.of (Representation.baseChange k' (X ⊗ Y).ρ)) =
        SplitK0.of (FDRep.of (Representation.baseChange k' X.ρ)) *
          SplitK0.of (FDRep.of (Representation.baseChange k' Y.ρ))
      rw [SplitK0.of_mul_of]; exact SplitK0.of_congr (baseChangeFDRepTensorIso k' X Y))

/-- `TauCeti.repRingBaseChange` sends $[V]$ to $[k' \otimes_k V]$. -/
@[simp, grind =] theorem repRingBaseChange_of {G : Type v} [Monoid G] (V : FDRep k G) :
    repRingBaseChange k' (SplitK0.of V) =
      SplitK0.of (FDRep.of (Representation.baseChange k' V.ρ)) := SplitK0.liftRingHom_of _ _ _ V

/-- `TauCeti.repRingBaseChange k'` sends $[V]$ to the class of `(baseChangeFDRep k').obj V`. -/
theorem repRingBaseChange_of_eq_baseChangeFDRep {G : Type v} [Monoid G] (V : FDRep k G) :
    repRingBaseChange k' (SplitK0.of V) = SplitK0.of ((baseChangeFDRep k').obj V) :=
  repRingBaseChange_of k' V

/-- Extending scalars from $k$ to itself is the identity ring homomorphism on $R_k(G)$. -/
@[simp] theorem repRingBaseChange_id {G : Type v} [Monoid G] :
    repRingBaseChange (k := k) k (G := G) = RingHom.id (repRing k G) :=
  SplitK0.ringHom_ext fun V ↦ by
    rw [repRingBaseChange_of, RingHom.id_apply]
    exact SplitK0.of_congr ((TensorProduct.lid k V).toFDRepIso fun g z ↦ by
      rw [FDRep.of_ρ', Representation.baseChange_apply]
      induction z using TensorProduct.inductionOn with
      | tmul a x => simp
      | add x y hx hy => simp_all)

/-- Scalar extension is transitive along a field tower $k \to k' \to k''$. -/
theorem repRingBaseChange_comp (k'' : Type u) [Field k''] [Algebra k' k''] [Algebra k k'']
    [IsScalarTower k k' k''] {G : Type v} [Monoid G] :
    (repRingBaseChange (k := k') k'' (G := G)).comp (repRingBaseChange (k := k) k' (G := G)) =
      repRingBaseChange (k := k) k'' :=
  SplitK0.ringHom_ext fun V ↦ by
    rw [RingHom.comp_apply, repRingBaseChange_of, repRingBaseChange_of, repRingBaseChange_of,
      FDRep.of_ρ']
    exact SplitK0.of_congr ((AlgebraTensorModule.cancelBaseChange k k' k'' k'' V).toFDRepIso
      fun g z ↦ by
        rw [FDRep.of_ρ', Representation.baseChange_apply]
        induction z using TensorProduct.inductionOn with
        | tmul a x =>
          induction x using TensorProduct.inductionOn with
          | tmul b y => simp
          | add p q hp hq => simp only [map_add, tmul_add, hp, hq]
        | add x y hx hy => simp_all)

/-- Elementwise field-tower law $\mathrm{bc}_{k''/k'}(\mathrm{bc}_{k'/k}(x)) =
\mathrm{bc}_{k''/k}(x)$. -/
theorem repRingBaseChange_repRingBaseChange (k'' : Type u) [Field k''] [Algebra k' k'']
    [Algebra k k''] [IsScalarTower k k' k''] {G : Type v} [Monoid G] (x : repRing k G) :
    repRingBaseChange k'' (repRingBaseChange k' x) = repRingBaseChange k'' x :=
  DFunLike.congr_fun (repRingBaseChange_comp k' k'') x

/-- Scalar extension preserves virtual dimension: $\varepsilon_{k', G}(\mathrm{bc}_{k'/k}(x)) =
\varepsilon_{k, G}(x)$. -/
@[simp, grind =] theorem repRingRank_repRingBaseChange {G : Type v} [Monoid G] (x : repRing k G) :
    repRingRank k' G (repRingBaseChange k' x) = repRingRank k G x := by
  have h : (repRingRank k' G).comp (repRingBaseChange (k := k) k' (G := G)) = repRingRank k G :=
    SplitK0.ringHom_ext fun V ↦ by
      rw [RingHom.comp_apply, repRingBaseChange_of, repRingRank_of, repRingRank_of]
      exact congrArg Nat.cast Module.finrank_baseChange
  exact DFunLike.congr_fun h x

/-- Scalar extension preserves and reflects membership in the augmentation ideal. -/
@[grind =]
theorem mem_repRingAugIdeal_repRingBaseChange_iff {G : Type v} [Monoid G] {x : repRing k G} :
    repRingBaseChange k' x ∈ repRingAugIdeal k' G ↔ x ∈ repRingAugIdeal k G := by
  rw [mem_repRingAugIdeal_iff, mem_repRingAugIdeal_iff, repRingRank_repRingBaseChange]

/-- Scalar extension maps $I_k(G)$ into $I_{k'}(G)$. -/
theorem _root_.Ideal.map_repRingBaseChange_repRingAugIdeal_le {G : Type v} [Monoid G] :
    Ideal.map (repRingBaseChange (k := k) k' (G := G)) (repRingAugIdeal k G) ≤
      repRingAugIdeal k' G := by
  rw [Ideal.map_le_iff_le_comap]
  exact fun _ hx ↦ (mem_repRingAugIdeal_repRingBaseChange_iff k').mpr hx

/-- Scalar extension intertwines virtual characters with `algebraMap k k'`. -/
@[simp, grind =]
theorem repRingCharacter_repRingBaseChange_apply {G : Type v} [Monoid G] (x : repRing k G) (g : G) :
    repRingCharacter k' G (repRingBaseChange k' x) g =
      algebraMap k k' (repRingCharacter k G x g) := by
  induction x using SplitK0.induction_on with
  | zero => simp
  | of V =>
    rw [repRingBaseChange_of, repRingCharacter_of, repRingCharacter_of, FDRep.character_of,
      Representation.character_baseChange, FDRep.character_ρ]
  | add a b ha hb => simp [ha, hb]
  | neg a ha => simp [ha]

/-- Scalar extension commutes with restriction along any $\varphi : G \to* H$. -/
@[simp] theorem repRingBaseChange_repRingRes {G : Type v} {H : Type v'} [Monoid G] [Monoid H]
    (φ : G →* H) (y : repRing k H) :
    repRingBaseChange k' (repRingRes k φ y) = repRingRes k' φ (repRingBaseChange k' y) := by
  have h : (repRingBaseChange (k := k) k' (G := G)).comp (repRingRes k φ) =
      (repRingRes k' φ).comp (repRingBaseChange (k := k) k' (G := H)) :=
    SplitK0.ringHom_ext fun V ↦ by
      simp only [RingHom.comp_apply, repRingRes_of, repRingBaseChange_of]
      convert congrArg (fun ρ : Representation k' G (k' ⊗[k] V) ↦ SplitK0.of (FDRep.of ρ))
        (Representation.baseChange_comp (A := k') V.ρ φ) using 1
      · rfl
      · rw [← FDRep.of_ρ_eq_self
          ((Action.res (FGModuleCat.{u} k') φ).obj (FDRep.of (Representation.baseChange k' V.ρ)))]
        rfl
  exact DFunLike.congr_fun h y

/-- Scalar extension commutes with contragredient duality on $R_k(G)$ for any group $G$. -/
@[simp] theorem repRingBaseChange_repRingDual {G : Type v} [Group G] (x : repRing k G) :
    repRingBaseChange k' (repRingDual k G x) = repRingDual k' G (repRingBaseChange k' x) := by
  have h : (repRingBaseChange (k := k) k' (G := G)).comp (repRingDual k G).toRingHom =
      (repRingDual k' G).toRingHom.comp (repRingBaseChange (k := k) k' (G := G)) :=
    SplitK0.ringHom_ext fun V ↦ by
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        repRingDual_of_eq_of_dual, repRingBaseChange_of, FDRep.of_ρ']
      refine SplitK0.of_congr
        ((TauCeti.Module.Dual.baseChangeEvaluationEquiv (R := k) (A := k') (M := V)).toFDRepIso
          fun g z ↦ ?_)
      rw [FDRep.of_ρ', FDRep.of_ρ']
      induction z using TensorProduct.inductionOn with
      | tmul a φ => ext v; simp [Module.Dual.transpose_apply]
      | add p q hp hq => simp only [map_add, hp, hq]
  exact DFunLike.congr_fun h x

/-- Scalar extension commutes with finite-index induction from $S \le G$. -/
@[simp] theorem repRingBaseChange_repRingInd {G : Type v} [Group G] (S : Subgroup G) [S.FiniteIndex]
    (z : repRing k S) :
    repRingBaseChange k' (repRingInd k S z) = repRingInd k' S (repRingBaseChange k' z) := by
  have h : (repRingBaseChange (k := k) k' (G := G)).toAddMonoidHom.comp (repRingInd k S) =
      (repRingInd k' S).comp (repRingBaseChange (k := k) k' (G := S)).toAddMonoidHom :=
    SplitK0.hom_ext fun V ↦ by
      simp only [AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
        repRingInd_of, repRingBaseChange_of]
      let e : (Representation.baseChange k' (indFDRep V).ρ).Equiv
          (indFDRep (FDRep.of (Representation.baseChange k' V.ρ))).ρ :=
        ((indFDRepForgetEquiv V).baseChange k').trans
          ((Rep.indBaseChangeEquiv (A := k') ((forget₂ (FDRep k S) (Rep k S)).obj V)).trans
            (indFDRepForgetEquiv (FDRep.of (Representation.baseChange k' V.ρ))).symm)
      refine SplitK0.of_congr (e.toLinearEquiv.toFDRepIso fun g x ↦ ?_)
      simpa only [FDRep.of_ρ', Representation.Equiv.toLinearEquiv_apply] using
        Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g x
  exact DFunLike.congr_fun h z

/-- For finite $G$ and $\mathrm{char}(k) = 0$, `TauCeti.repRingBaseChange k'` is injective. -/
theorem repRingBaseChange_injective {G : Type v} [Group G] [Finite G] [CharZero k] :
    Function.Injective (repRingBaseChange (k := k) k' (G := G)) := by
  intro x y hxy
  apply repRingCharacter_injective
  ext g
  apply (algebraMap k k').injective
  rw [← repRingCharacter_repRingBaseChange_apply, ← repRingCharacter_repRingBaseChange_apply, hxy]

end BaseChange

/-! ### $I_k(G)$-adic completion of the representation ring -/

section AdicCompletion

variable (k : Type u) (G : Type v) [Field k] [Monoid G]

/-- $I_k(G)$-adic completion $\widehat{R_k(G)}_{I_k(G)}$ as coherent residue sequences. -/
noncomputable abbrev repRingAdicCompletion := RingHom.AdicCompletion (repRingRank k G)

/-- Canonical completion ring homomorphism $j_{k, G} : R_k(G) \to+* \widehat{R_k(G)}_{I_k(G)}$. -/
noncomputable def toRepRingAdicCompletion : repRing k G →+* repRingAdicCompletion k G :=
  RingHom.toAdicCompletion (repRingRank k G)

/-- Unfolding `TauCeti.toRepRingAdicCompletion`. -/
lemma toRepRingAdicCompletion_def :
    toRepRingAdicCompletion k G = RingHom.toAdicCompletion (repRingRank k G) := (rfl)

/-- The $n$-th coordinate of `TauCeti.toRepRingAdicCompletion k G x` is $x \bmod I_k(G)^n$. -/
@[simp, grind =] lemma val_toRepRingAdicCompletion_apply (x : repRing k G) (n : ℕ) :
    (toRepRingAdicCompletion k G x).val n = Ideal.Quotient.mk (repRingAugIdeal k G ^ n) x := (rfl)

/-- The kernel of `TauCeti.toRepRingAdicCompletion k G` is $\bigcap_{n \in \mathbb{N}} I_k(G)^n$. -/
theorem ker_toRepRingAdicCompletion_eq_iInf :
    RingHom.ker (toRepRingAdicCompletion k G) = ⨅ n : ℕ, repRingAugIdeal k G ^ n :=
  RingHom.ker_toAdicCompletion_eq_iInf (repRingRank k G)

/-- Ring isomorphism between `repRingAdicCompletion k G` and Mathlib's `AdicCompletion`. -/
noncomputable def repRingAdicCompletionRingEquiv :
    repRingAdicCompletion k G ≃+* _root_.AdicCompletion (repRingAugIdeal k G) (repRing k G) :=
  RingHom.adicCompletionRingEquiv (repRingRank k G)

/-- Unfolding `TauCeti.repRingAdicCompletionRingEquiv`. -/
lemma repRingAdicCompletionRingEquiv_def :
    repRingAdicCompletionRingEquiv k G = RingHom.adicCompletionRingEquiv (repRingRank k G) := (rfl)

/-- Coordinate evaluation of `TauCeti.repRingAdicCompletionRingEquiv k G`. -/
@[simp, grind =]
lemma val_repRingAdicCompletionRingEquiv_apply (x : repRingAdicCompletion k G) (n : ℕ) :
    (repRingAdicCompletionRingEquiv k G x).val n =
      RingHom.adicQuotientRingEquiv (repRingRank k G) n (x.val n) := (rfl)

/-- Coordinate evaluation of `(repRingAdicCompletionRingEquiv k G).symm`. -/
@[simp, grind =] lemma repRingAdicCompletionRingEquiv_symm_val
    (y : _root_.AdicCompletion (repRingAugIdeal k G) (repRing k G)) (n : ℕ) :
    ((repRingAdicCompletionRingEquiv k G).symm y).val n =
      (RingHom.adicQuotientRingEquiv (repRingRank k G) n).symm
        (_root_.AdicCompletion.eval (repRingAugIdeal k G) (repRing k G) n y) := (rfl)

/-- `repRingAdicCompletionRingEquiv` intertwines `toRepRingAdicCompletion` with
`AdicCompletion.of`. -/
@[simp, grind =] theorem repRingAdicCompletionRingEquiv_toRepRingAdicCompletion (x : repRing k G) :
    repRingAdicCompletionRingEquiv k G (toRepRingAdicCompletion k G x) =
      _root_.AdicCompletion.of (repRingAugIdeal k G) (repRing k G) x :=
  RingHom.adicCompletionRingEquiv_toAdicCompletion (repRingRank k G) x

/-- For every field $k$ and monoid $G$, $\widehat{R_k(G)}_{I_k(G)}$ is nontrivial. -/
instance instNontrivialRepRingAdicCompletion : Nontrivial (repRingAdicCompletion k G) :=
  RingHom.nontrivial_adicCompletion_of_nontrivial (repRingRank k G)

end AdicCompletion

/-! ### Explicit cyclic order-two augmentation and $I_{\mathbb{Q}}(C_2)$-adic separation -/

section ZModTwo

/-- Nontrivial sign character $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z}) \to*
\mathbb{Q}^\times$. -/
noncomputable def repRingZModTwoSignChar : Multiplicative (ZMod 2) →* ℚˣ :=
  (zmodMonoidHomEquiv 2 ℚˣ).symm ⟨-1, by norm_num⟩

/-- Unfolding `TauCeti.repRingZModTwoSignChar`. -/
lemma repRingZModTwoSignChar_def :
    repRingZModTwoSignChar = (zmodMonoidHomEquiv 2 ℚˣ).symm ⟨-1, by norm_num⟩ := (rfl)

/-- Evaluation of `TauCeti.repRingZModTwoSignChar` at `Multiplicative.ofAdd a`. -/
@[simp, grind =] theorem repRingZModTwoSignChar_ofAdd (a : ZMod 2) :
    repRingZModTwoSignChar (Multiplicative.ofAdd a) = (-1 : ℚˣ) ^ a.val :=
  zmodMonoidHomEquiv_symm_apply ⟨-1, by norm_num⟩ a

/-- Value of `TauCeti.repRingZModTwoSignChar` at the generator `Multiplicative.ofAdd 1`. -/
theorem repRingZModTwoSignChar_ofAdd_one : repRingZModTwoSignChar (Multiplicative.ofAdd 1) = -1 :=
  zmodMonoidHomEquiv_symm_apply_ofAdd_one ⟨-1, by norm_num⟩

/-- The sign character `TauCeti.repRingZModTwoSignChar` is nontrivial. -/
theorem repRingZModTwoSignChar_ne_one : repRingZModTwoSignChar ≠ 1 := by
  intro h
  have h1 := congrArg (fun χ : Multiplicative (ZMod 2) →* ℚˣ ↦ (χ (Multiplicative.ofAdd 1) : ℚ)) h
  simp only [repRingZModTwoSignChar_ofAdd_one, Units.val_neg, Units.val_one, MonoidHom.one_apply]
    at h1
  norm_num at h1

/-- Reduced sign class $e := [\mathbb{Q}_{\mathrm{sgn}}] - 1 \in R_{\mathbb{Q}}(C_2)$. -/
noncomputable def repRingZModTwoSignReduced : repRing ℚ (Multiplicative (ZMod 2)) :=
  SplitK0.of (FDRep.ofLinearCharacter repRingZModTwoSignChar) - 1

/-- Unfolding `TauCeti.repRingZModTwoSignReduced`. -/
lemma repRingZModTwoSignReduced_def :
    repRingZModTwoSignReduced = SplitK0.of (FDRep.ofLinearCharacter repRingZModTwoSignChar) - 1 :=
  (rfl)

/-- The reduced sign class $e = [\mathbb{Q}_{\mathrm{sgn}}] - 1$ belongs to $I_{\mathbb{Q}}(C_2)$.
-/
theorem repRingZModTwoSignReduced_mem_repRingAugIdeal :
    repRingZModTwoSignReduced ∈ repRingAugIdeal ℚ (Multiplicative (ZMod 2)) :=
  ofLinearCharacter_sub_one_mem_repRingAugIdeal repRingZModTwoSignChar

/-- The reduced sign class $e$ has virtual dimension zero. -/
@[simp, grind =] theorem repRingRank_repRingZModTwoSignReduced :
    repRingRank ℚ (Multiplicative (ZMod 2)) repRingZModTwoSignReduced = 0 :=
  mem_repRingAugIdeal_iff.mp repRingZModTwoSignReduced_mem_repRingAugIdeal

/-- The reduced sign class $e = [\mathbb{Q}_{\mathrm{sgn}}] - 1$ is nonzero in
$R_{\mathbb{Q}}(C_2)$. -/
theorem repRingZModTwoSignReduced_ne_zero : repRingZModTwoSignReduced ≠ 0 :=
  ofLinearCharacter_sub_one_ne_zero repRingZModTwoSignChar_ne_one

private theorem repRingCharacter_repRingZModTwoSignReduced_ofAdd_one :
    repRingCharacter ℚ (Multiplicative (ZMod 2)) repRingZModTwoSignReduced
      (Multiplicative.ofAdd 1) = -2 := by
  rw [repRingZModTwoSignReduced_def, map_sub, repRingCharacter_of, map_one, Pi.sub_apply,
    Pi.one_apply, FDRep.char_ofLinearCharacter, repRingZModTwoSignChar_ofAdd_one, Units.val_neg,
    Units.val_one]
  norm_num

/-- Fundamental quadratic relation $e^2 = -2 e$ in $R_{\mathbb{Q}}(C_2)$. -/
theorem repRingZModTwoSignReduced_sq :
    repRingZModTwoSignReduced ^ 2 = -2 * repRingZModTwoSignReduced := by
  apply repRingCharacter_injective
  ext g
  rcases g.eq_one_or_eq_ofAdd_one with rfl | rfl
  · simp
  · simp only [map_pow, map_mul, map_neg, map_ofNat, Pi.pow_apply, Pi.mul_apply, Pi.neg_apply,
      Pi.ofNat_apply, repRingCharacter_repRingZModTwoSignReduced_ofAdd_one]
    norm_num

/-- Power formula $e^{n+1} = (-2)^n e$ in $R_{\mathbb{Q}}(C_2)$ for all $n \in \mathbb{N}$. -/
theorem repRingZModTwoSignReduced_pow_succ (n : ℕ) : repRingZModTwoSignReduced ^ (n + 1) =
      (-2 : repRing ℚ (Multiplicative (ZMod 2))) ^ n * repRingZModTwoSignReduced := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      repRingZModTwoSignReduced ^ (n + 2)
        = repRingZModTwoSignReduced ^ (n + 1) * repRingZModTwoSignReduced := by rw [pow_succ]
      _ = (-2 : repRing ℚ (Multiplicative (ZMod 2))) ^ n * repRingZModTwoSignReduced ^ 2 := by
        rw [ih, mul_assoc, sq]
      _ = (-2 : repRing ℚ (Multiplicative (ZMod 2))) ^ (n + 1) * repRingZModTwoSignReduced := by
        rw [repRingZModTwoSignReduced_sq, ← mul_assoc, ← pow_succ]

private theorem character_zmod_two_ofAdd_one_eq (V : FDRep ℚ (Multiplicative (ZMod 2))) :
    V.character (Multiplicative.ofAdd 1) =
      2 * (Module.finrank ℚ (Representation.invariants V.ρ) : ℚ) - (Module.finrank ℚ V : ℚ) := by
  have hav := FDRep.average_char_eq_finrank_invariants V
  have hcard : Nat.card (Multiplicative (ZMod 2)) = 2 := by simp
  rw [hcard, sum_cyclicTwo V.character, FDRep.char_one] at hav
  linarith

private theorem repRingReducedOf_zmod_two_eq_zsmul (V : FDRep ℚ (Multiplicative (ZMod 2))) :
    repRingReducedOf V =
      ((Module.finrank ℚ V : ℤ) - (Module.finrank ℚ (Representation.invariants V.ρ) : ℤ)) •
        repRingZModTwoSignReduced := by
  apply repRingCharacter_injective
  ext g
  rcases g.eq_one_or_eq_ofAdd_one with rfl | rfl
  · simp
  · rw [repRingReducedOf_def, map_sub, repRingCharacter_of, map_natCast, map_zsmul]
    simp only [Pi.sub_apply, Pi.natCast_apply, Pi.smul_apply, zsmul_eq_mul, Int.cast_sub,
      Int.cast_natCast, character_zmod_two_ofAdd_one_eq,
      repRingCharacter_repRingZModTwoSignReduced_ofAdd_one]
    ring

/-- Every element of $I_{\mathbb{Q}}(C_2)$ is an integer multiple of the reduced sign class $e$. -/
theorem exists_zsmul_eq_of_mem_repRingAugIdeal_zmod_two {x : repRing ℚ (Multiplicative (ZMod 2))}
    (hx : x ∈ repRingAugIdeal ℚ (Multiplicative (ZMod 2))) :
    ∃ m : ℤ, x = m • repRingZModTwoSignReduced := by
  obtain ⟨V, W, -, -, rfl⟩ := exists_eq_sub_of_mem_repRingAugIdeal hx
  refine ⟨((Module.finrank ℚ V : ℤ) - (Module.finrank ℚ (Representation.invariants V.ρ) : ℤ)) -
    ((Module.finrank ℚ W : ℤ) - (Module.finrank ℚ (Representation.invariants W.ρ) : ℤ)), ?_⟩
  rw [sub_zsmul, ← repRingReducedOf_zmod_two_eq_zsmul V, ← repRingReducedOf_zmod_two_eq_zsmul W]
  abel

/-- $I_{\mathbb{Q}}(C_2)$ is generated as an ideal of $R_{\mathbb{Q}}(C_2)$ by $e$. -/
theorem repRingAugIdeal_zmod_two_eq_span :
    repRingAugIdeal ℚ (Multiplicative (ZMod 2)) = Ideal.span {repRingZModTwoSignReduced} := by
  apply le_antisymm
  · intro x hx
    obtain ⟨m, rfl⟩ := exists_zsmul_eq_of_mem_repRingAugIdeal_zmod_two hx
    rw [Ideal.mem_span_singleton]
    exact ⟨(m : repRing ℚ (Multiplicative (ZMod 2))), by rw [zsmul_eq_mul, mul_comm]⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact repRingZModTwoSignReduced_mem_repRingAugIdeal

/-- Power formula $I_{\mathbb{Q}}(C_2)^{n+1} = ((-2)^n e)$ for all $n \in \mathbb{N}$. -/
theorem repRingAugIdeal_zmod_two_pow_succ (n : ℕ) :
    (repRingAugIdeal ℚ (Multiplicative (ZMod 2))) ^ (n + 1) =
      Ideal.span {(-2 : repRing ℚ (Multiplicative (ZMod 2))) ^ n * repRingZModTwoSignReduced} := by
  rw [repRingAugIdeal_zmod_two_eq_span, Ideal.span_singleton_pow,
    repRingZModTwoSignReduced_pow_succ]

private theorem exists_int_repRingCharacter_zmod_two_ofAdd_one
    (y : repRing ℚ (Multiplicative (ZMod 2))) :
    ∃ c : ℤ, repRingCharacter ℚ (Multiplicative (ZMod 2)) y (Multiplicative.ofAdd 1) = (c : ℚ) := by
  induction y using SplitK0.induction_on with
  | zero => exact ⟨0, by simp⟩
  | of V =>
    refine ⟨2 * (Module.finrank ℚ (Representation.invariants V.ρ) : ℤ) -
      (Module.finrank ℚ V : ℤ), ?_⟩
    rw [repRingCharacter_of, character_zmod_two_ofAdd_one_eq]; push_cast; ring
  | add a b ha hb =>
    obtain ⟨ca, hca⟩ := ha; obtain ⟨cb, hcb⟩ := hb
    exact ⟨ca + cb, by simp [hca, hcb]⟩
  | neg a ha =>
    obtain ⟨ca, hca⟩ := ha
    exact ⟨-ca, by simp [hca]⟩

/-- The intersection $\bigcap_{n \in \mathbb{N}} I_{\mathbb{Q}}(C_2)^n$ vanishes in
$R_{\mathbb{Q}}(C_2)$. -/
theorem iInf_pow_repRingAugIdeal_zmod_two :
    (⨅ n : ℕ, (repRingAugIdeal ℚ (Multiplicative (ZMod 2))) ^ n) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hx1 : x ∈ repRingAugIdeal ℚ (Multiplicative (ZMod 2)) := by
    simpa only [pow_one] using Ideal.mem_iInf.mp hx 1
  obtain ⟨m, rfl⟩ := exists_zsmul_eq_of_mem_repRingAugIdeal_zmod_two hx1
  suffices hm : m = 0 by rw [hm, zero_smul]
  by_contra hm
  have hmem : m • repRingZModTwoSignReduced ∈
      (repRingAugIdeal ℚ (Multiplicative (ZMod 2))) ^ (m.natAbs + 1) :=
    Ideal.mem_iInf.mp hx (m.natAbs + 1)
  rw [repRingAugIdeal_zmod_two_pow_succ, Ideal.mem_span_singleton] at hmem
  obtain ⟨y, hy⟩ := hmem
  obtain ⟨c, hc⟩ := exists_int_repRingCharacter_zmod_two_ofAdd_one y
  have hchar := congrArg
    (fun z ↦ repRingCharacter ℚ (Multiplicative (ZMod 2)) z (Multiplicative.ofAdd 1)) hy
  simp only [zsmul_eq_mul, map_mul, map_intCast, map_pow, map_neg, map_ofNat, Pi.mul_apply,
    Pi.intCast_apply, Pi.pow_apply, Pi.neg_apply, Pi.ofNat_apply, hc,
    repRingCharacter_repRingZModTwoSignReduced_ofAdd_one] at hchar
  have hint : m * (-2 : ℤ) = ((-2 : ℤ) ^ m.natAbs * (-2 : ℤ)) * c := by exact_mod_cast hchar
  have hm_eq : m = (-2 : ℤ) ^ m.natAbs * c := by
    apply mul_right_cancel₀ (show (-2 : ℤ) ≠ 0 by decide)
    rw [hint, mul_right_comm]
  have hdvd : 2 ^ m.natAbs ∣ m.natAbs := by
    refine ⟨c.natAbs, ?_⟩
    have habs := congrArg Int.natAbs hm_eq
    simpa [Int.natAbs_mul, Int.natAbs_pow] using habs
  exact Nat.not_le_of_gt m.natAbs.lt_two_pow_self
    (Nat.le_of_dvd (Int.natAbs_pos.mpr hm) hdvd)

/-- On $C_2$ over $\mathbb{Q}$, `TauCeti.toRepRingAdicCompletion` has trivial kernel. -/
theorem ker_toRepRingAdicCompletion_zmod_two :
    RingHom.ker (toRepRingAdicCompletion ℚ (Multiplicative (ZMod 2))) = ⊥ := by
  rw [ker_toRepRingAdicCompletion_eq_iInf, iInf_pow_repRingAugIdeal_zmod_two]

/-- On $C_2$ over $\mathbb{Q}$, `TauCeti.toRepRingAdicCompletion` is injective. -/
theorem toRepRingAdicCompletion_zmod_two_injective :
    Function.Injective (toRepRingAdicCompletion ℚ (Multiplicative (ZMod 2))) :=
  (RingHom.injective_iff_ker_eq_bot _).mpr ker_toRepRingAdicCompletion_zmod_two

end ZModTwo

end TauCeti
