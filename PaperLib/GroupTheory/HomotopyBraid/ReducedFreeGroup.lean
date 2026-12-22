module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

import Mathlib.Tactic.Group

/-!
# Milnor's Reduced Free Groups

This module defines Milnor's reduced free group $\mathcal{R}F_n$ on $n$ generators as the
quotient of the free group $\mathrm{FreeGroup}(\mathrm{Fin}\;n)$ by the normal closure of the
commutators $[w x_i w^{-1}, x_i]$ asserting that every generator commutes with all of its
conjugates. It develops the universal property, functorial maps, symmetric-group automorphisms,
last-generator projection and its abelian kernel, ordered generator products, and descent of
basis-conjugating automorphisms of $\mathrm{FreeGroup}(\mathrm{Fin}\;n)$.

## Main declarations

- `ReducedFreeGroup.relSet`, `ReducedFreeGroup.relNormal`, `ReducedFreeGroup`: Milnor's defining
  relator set, its normal closure, and the reduced free group quotient on `Fin n`.
- `ReducedFreeGroup.mk`, `ReducedFreeGroup.of`, `ReducedFreeGroup.subsingleton_zero`: canonical
  quotient homomorphism, standard generators, and triviality on zero generators.
- `ReducedFreeGroup.commute_conj_of`, `ReducedFreeGroup.commute_conj_of_conj_of`,
  `ReducedFreeGroup.commute_of_mem_normalClosure_of`: commutation of conjugates of each generator
  and commutativity of the normal closure of a single generator.
- `ReducedFreeGroup.lift`, `ReducedFreeGroup.hom_ext`, `ReducedFreeGroup.map`,
  `ReducedFreeGroup.permAut`, `ReducedFreeGroup.permAutHom`: universal property, extensionality,
  functorial maps, and permutation automorphisms.
- `ReducedFreeGroup.castSucc`, `ReducedFreeGroup.killLast`,
  `ReducedFreeGroup.ker_killLast_eq_normalClosure`, `ReducedFreeGroup.commute_of_mem_ker_killLast`,
  `ReducedFreeGroup.eq_mul_castSucc_killLast`: inclusion and projection along `n → n + 1`,
  identification and commutativity of `ker (killLast n)`, and semidirect-style factorization.
- `ReducedFreeGroup.orderedGenProd`, `ReducedFreeGroup.descendBasisConjAut`: ordered product of
  generators and descent of basis-conjugating free-group automorphisms.

## References

* Emmanuel Graff, *Homotopy braid groups are torsion-free*, arXiv:2405.04422 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped commutatorElement

namespace ReducedFreeGroup

/-- Milnor's defining relator set in `FreeGroup (Fin n)`, consisting of all commutators
`⁅w * FreeGroup.of i * w⁻¹, FreeGroup.of i⁆` between a generator and its conjugates. -/
def relSet (n : ℕ) : Set (FreeGroup (Fin n)) :=
  { x | ∃ (i : Fin n) (w : FreeGroup (Fin n)),
    x = ⁅w * FreeGroup.of i * w⁻¹, FreeGroup.of i⁆ }

/-- Definitional formula for `relSet n`. -/
lemma relSet_def (n : ℕ) :
    relSet n = { x | ∃ (i : Fin n) (w : FreeGroup (Fin n)),
      x = ⁅w * FreeGroup.of i * w⁻¹, FreeGroup.of i⁆ } :=
  (rfl)

/-- The defining normal subgroup `Subgroup.normalClosure (relSet n)` of `FreeGroup (Fin n)`. -/
def relNormal (n : ℕ) : Subgroup (FreeGroup (Fin n)) :=
  Subgroup.normalClosure (relSet n)

/-- Definitional formula for `relNormal n`. -/
lemma relNormal_def (n : ℕ) : relNormal n = Subgroup.normalClosure (relSet n) :=
  (rfl)

/-- Normality of `relNormal n` in `FreeGroup (Fin n)`. -/
instance instNormalRelNormal (n : ℕ) : (relNormal n).Normal :=
  Subgroup.normalClosure_normal

end ReducedFreeGroup

/-- Milnor's reduced free group $\mathcal{R}F_n$ on `n` generators, defined as the quotient of
`FreeGroup (Fin n)` by the normal closure of the commutators `[w * x_i * w⁻¹, x_i]`. -/
abbrev ReducedFreeGroup (n : ℕ) : Type :=
  FreeGroup (Fin n) ⧸ ReducedFreeGroup.relNormal n

namespace ReducedFreeGroup

/-! ### 1. Quotient Projection, Generators, and Commutation Relations -/

section Basic

/-- The canonical quotient homomorphism `FreeGroup (Fin n) →* ReducedFreeGroup n`. -/
def mk (n : ℕ) : FreeGroup (Fin n) →* ReducedFreeGroup n :=
  QuotientGroup.mk' (relNormal n)

/-- Definitional formula for `mk n`. -/
lemma mk_def (n : ℕ) : mk n = QuotientGroup.mk' (relNormal n) :=
  (rfl)

/-- The canonical quotient homomorphism `mk n` is surjective. -/
theorem mk_surjective (n : ℕ) : Function.Surjective (mk n) :=
  QuotientGroup.mk'_surjective (relNormal n)

/-- An element of `FreeGroup (Fin n)` maps to `1` in `ReducedFreeGroup n` if and only if it
belongs to `relNormal n`. -/
theorem mk_eq_one_iff {n : ℕ} {x : FreeGroup (Fin n)} : mk n x = 1 ↔ x ∈ relNormal n :=
  QuotientGroup.eq_one_iff x

/-- Induction principle for `ReducedFreeGroup n` via `mk n`. -/
@[induction_eliminator]
theorem induction_on {n : ℕ} {P : ReducedFreeGroup n → Prop} (g : ReducedFreeGroup n)
    (h : ∀ w : FreeGroup (Fin n), P (mk n w)) : P g :=
  Quotient.inductionOn g h

/-- The `i`-th standard generator of `ReducedFreeGroup n`. -/
def of {n : ℕ} (i : Fin n) : ReducedFreeGroup n :=
  mk n (FreeGroup.of i)

/-- Definitional formula for `of i`. -/
lemma of_def {n : ℕ} (i : Fin n) : of i = mk n (FreeGroup.of i) :=
  (rfl)

/-- The standard generators `of i` generate `ReducedFreeGroup n`. -/
@[simp]
theorem closure_range_of (n : ℕ) :
    Subgroup.closure (Set.range (of : Fin n → ReducedFreeGroup n)) = ⊤ := by
  have hrange : Set.range (of : Fin n → ReducedFreeGroup n) =
      mk n '' Set.range (FreeGroup.of : Fin n → FreeGroup (Fin n)) := by
    ext g
    simp [of_def, Set.mem_image]
  rw [hrange, ← MonoidHom.map_closure, FreeGroup.closure_range_of, Subgroup.map_top]
  exact MonoidHom.range_eq_top.mpr (mk_surjective n)

/-- On zero generators, `ReducedFreeGroup 0` is a subsingleton. -/
theorem subsingleton_zero : Subsingleton (ReducedFreeGroup 0) := by
  refine ⟨fun a b ↦ ?_⟩
  have htriv : ∀ x : FreeGroup (Fin 0), x = 1 := fun x ↦ by
    induction x using FreeGroup.induction_on with
    | one => rfl
    | of i => exact i.elim0
    | inv_of i => exact i.elim0
    | mul x y hx hy => rw [hx, hy, mul_one]
  induction a with | h x => induction b with | h y =>
  rw [htriv x, htriv y]

/-- Every generator `of i` commutes with every conjugate `w * of i * w⁻¹` in
`ReducedFreeGroup n`. -/
theorem commute_conj_of {n : ℕ} (i : Fin n) (w : ReducedFreeGroup n) :
    Commute (w * of i * w⁻¹) (of i) := by
  obtain ⟨v, rfl⟩ := mk_surjective n w
  rw [← commutatorElement_eq_one_iff_commute, of_def, ← map_inv, ← map_mul, ← map_mul,
    ← map_commutatorElement, mk_eq_one_iff, relNormal_def]
  exact Subgroup.subset_normalClosure ⟨i, v, rfl⟩

/-- Any two conjugates of the same generator `of i` commute in `ReducedFreeGroup n`. -/
theorem commute_conj_of_conj_of {n : ℕ} (i : Fin n) (u v : ReducedFreeGroup n) :
    Commute (u * of i * u⁻¹) (v * of i * v⁻¹) := by
  have h := congrArg (MulAut.conj v) (commute_conj_of i (v⁻¹ * u)).eq
  simpa [Commute, SemiconjBy, MulAut.conj_apply, mul_assoc] using h

/-- The normal closure of a single generator `{of i}` in `ReducedFreeGroup n` is commutative. -/
theorem commute_of_mem_normalClosure_of {n : ℕ} (i : Fin n) {a b : ReducedFreeGroup n}
    (ha : a ∈ Subgroup.normalClosure ({of i} : Set (ReducedFreeGroup n)))
    (hb : b ∈ Subgroup.normalClosure ({of i} : Set (ReducedFreeGroup n))) : Commute a b := by
  have hconj : ∀ x ∈ Group.conjugatesOfSet ({of i} : Set (ReducedFreeGroup n)),
      ∀ y ∈ Group.conjugatesOfSet ({of i} : Set (ReducedFreeGroup n)), Commute x y := by
    intro x hx y hy
    rw [Group.mem_conjugatesOfSet_iff] at hx hy
    obtain ⟨z, hz, hzx⟩ := hx
    obtain ⟨z', hz', hzy⟩ := hy
    rw [Set.mem_singleton_iff] at hz hz'
    subst hz hz'
    rw [isConj_iff] at hzx hzy
    obtain ⟨u, rfl⟩ := hzx
    obtain ⟨v, rfl⟩ := hzy
    exact commute_conj_of_conj_of i u v
  refine Subgroup.closure_induction (fun x hx ↦ ?_) (Commute.one_left b)
    (fun x y _ _ hx hy ↦ hx.mul_left hy) (fun x _ hx ↦ hx.inv_left) ha
  refine Subgroup.closure_induction (fun y hy ↦ hconj x hx y hy) (Commute.one_right x)
    (fun y z _ _ hy hz ↦ hy.mul_right hz) (fun y _ hy ↦ hy.inv_right) hb

end Basic

/-! ### 2. Universal Property, Functoriality, and Permutation Automorphisms -/

section UniversalAndMaps

/-- Universal property of `ReducedFreeGroup n`: any map `f : Fin n → G` into a group `G`
whose induced free-group homomorphism makes each `f i` commute with all conjugates of `f i` by
images of `FreeGroup.lift f` descends uniquely to `ReducedFreeGroup n →* G`. -/
def lift {n : ℕ} {G : Type*} [Group G] (f : Fin n → G)
    (hf : ∀ (i : Fin n) (w : FreeGroup (Fin n)),
      Commute (FreeGroup.lift f w * f i * (FreeGroup.lift f w)⁻¹) (f i)) :
    ReducedFreeGroup n →* G :=
  QuotientGroup.lift (relNormal n) (FreeGroup.lift f) fun x hx ↦ by
    have hle : relNormal n ≤ (FreeGroup.lift f).ker := by
      rw [relNormal_def]
      refine Subgroup.normalClosure_le_normal ?_
      rintro y ⟨i, w, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_commutatorElement, map_mul, map_mul, map_inv,
        FreeGroup.lift_apply_of, commutatorElement_eq_one_iff_commute]
      exact hf i w
    exact hle hx

/-- Definitional formula for `lift f hf`. -/
lemma lift_def {n : ℕ} {G : Type*} [Group G] (f : Fin n → G)
    (hf : ∀ (i : Fin n) (w : FreeGroup (Fin n)),
      Commute (FreeGroup.lift f w * f i * (FreeGroup.lift f w)⁻¹) (f i)) :
    lift f hf = QuotientGroup.lift (relNormal n) (FreeGroup.lift f) (fun x hx ↦ by
      have hle : relNormal n ≤ (FreeGroup.lift f).ker := by
        rw [relNormal_def]
        refine Subgroup.normalClosure_le_normal ?_
        rintro y ⟨i, w, rfl⟩
        rw [SetLike.mem_coe, MonoidHom.mem_ker, map_commutatorElement, map_mul, map_mul, map_inv,
          FreeGroup.lift_apply_of, commutatorElement_eq_one_iff_commute]
        exact hf i w
      exact hle hx) :=
  (rfl)

/-- Evaluating `lift f hf` on `mk n w` agrees with `FreeGroup.lift f w`. -/
@[simp]
lemma lift_mk {n : ℕ} {G : Type*} [Group G] (f : Fin n → G) (hf) (w : FreeGroup (Fin n)) :
    lift f hf (mk n w) = FreeGroup.lift f w :=
  rfl

/-- Evaluating `lift f hf` on the generator `of i` yields `f i`. -/
@[simp, grind =]
theorem lift_of {n : ℕ} {G : Type*} [Group G] (f : Fin n → G) (hf) (i : Fin n) :
    lift f hf (of i) = f i :=
  FreeGroup.lift_apply_of

/-- Two group homomorphisms out of `ReducedFreeGroup n` agree if they agree on every standard
generator `of i`. -/
@[ext]
theorem hom_ext {n : ℕ} {G : Type*} [Group G] {φ ψ : ReducedFreeGroup n →* G}
    (h : ∀ i : Fin n, φ (of i) = ψ (of i)) : φ = ψ := by
  apply MonoidHom.ext
  intro g
  induction g using ReducedFreeGroup.induction_on with
  | h w =>
    have hfree : φ.comp (mk n) = ψ.comp (mk n) := by
      ext i
      exact h i
    exact DFunLike.congr_fun hfree w

/-- Functorial group homomorphism `ReducedFreeGroup m →* ReducedFreeGroup n` induced by an
index map `f : Fin m → Fin n`. -/
def map {m n : ℕ} (f : Fin m → Fin n) : ReducedFreeGroup m →* ReducedFreeGroup n :=
  lift (fun i ↦ of (f i)) fun i _ ↦ commute_conj_of (f i) _

/-- Definitional formula for `map f`. -/
lemma map_def {m n : ℕ} (f : Fin m → Fin n) :
    map f = lift (fun i ↦ of (f i)) (fun i _ ↦ commute_conj_of (f i) _) :=
  (rfl)

/-- Evaluating `map f` on `of i` yields `of (f i)`. -/
@[simp, grind =]
theorem map_of {m n : ℕ} (f : Fin m → Fin n) (i : Fin m) : map f (of i) = of (f i) :=
  lift_of _ _ i

/-- Intertwining between `map f` and `FreeGroup.map f` along `mk`. -/
theorem map_mk {m n : ℕ} (f : Fin m → Fin n) (w : FreeGroup (Fin m)) :
    map f (mk m w) = mk n (FreeGroup.map f w) := by
  have hcomp : (map f).comp (mk m) = (mk n).comp (FreeGroup.map f) := by
    ext i
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, FreeGroup.map.of, ← of_def, ← of_def, map_of]
  exact DFunLike.congr_fun hcomp w

/-- Functoriality on the identity index map. -/
@[simp]
theorem map_id (n : ℕ) : map (id : Fin n → Fin n) = MonoidHom.id (ReducedFreeGroup n) := by
  apply hom_ext
  intro i
  simp

/-- Functoriality on composition of index maps. -/
theorem map_comp {m n k : ℕ} (g : Fin n → Fin k) (f : Fin m → Fin n) :
    map (g ∘ f) = (map g).comp (map f) := by
  apply hom_ext
  intro i
  simp

/-- The automorphism of `ReducedFreeGroup n` induced by a permutation `σ : Equiv.Perm (Fin n)`. -/
def permAut {n : ℕ} (σ : Equiv.Perm (Fin n)) : MulAut (ReducedFreeGroup n) :=
  MonoidHom.toMulEquiv (map σ) (map σ.symm)
    (by
      rw [← map_comp]
      convert map_id n
      ext i
      simp)
    (by
      rw [← map_comp]
      convert map_id n
      ext i
      simp)

/-- Definitional formula for `permAut σ`. -/
lemma permAut_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permAut σ : ReducedFreeGroup n →* ReducedFreeGroup n) = map σ :=
  (rfl)

/-- Evaluating `permAut σ` on `of i` gives `of (σ i)`. -/
@[simp, grind =]
theorem permAut_of {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    permAut σ (of i) = of (σ i) :=
  map_of σ i

/-- The inverse of `permAut σ` is `permAut σ⁻¹`. -/
@[simp]
theorem permAut_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permAut σ).symm = permAut σ⁻¹ :=
  rfl

/-- Group homomorphism `Equiv.Perm (Fin n) →* MulAut (ReducedFreeGroup n)` sending a permutation
to its induced generator-permuting automorphism. -/
def permAutHom (n : ℕ) : Equiv.Perm (Fin n) →* MulAut (ReducedFreeGroup n) where
  toFun := permAut
  map_one' := by
    apply MulEquiv.toMonoidHom_injective
    apply hom_ext
    intro i
    simp
  map_mul' σ τ := by
    apply MulEquiv.toMonoidHom_injective
    apply hom_ext
    intro i
    simp

/-- Evaluating `permAutHom n` at `σ` yields `permAut σ`. -/
@[simp]
theorem permAutHom_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) : permAutHom n σ = permAut σ :=
  rfl

end UniversalAndMaps

/-! ### 3. Inclusion, Last-Generator Projection, and Abelian Kernel -/

section CastSuccAndKillLast

/-- Inclusion homomorphism `ReducedFreeGroup n →* ReducedFreeGroup (n + 1)` sending `of i` to
`of i.castSucc`. -/
def castSucc (n : ℕ) : ReducedFreeGroup n →* ReducedFreeGroup (n + 1) :=
  map Fin.castSucc

/-- Definitional formula for `castSucc n`. -/
lemma castSucc_def (n : ℕ) : castSucc n = map Fin.castSucc :=
  (rfl)

/-- Evaluating `castSucc n` on `of i` gives `of i.castSucc`. -/
@[simp, grind =]
theorem castSucc_of {n : ℕ} (i : Fin n) : castSucc n (of i) = of i.castSucc :=
  map_of Fin.castSucc i

/-- Projection homomorphism `ReducedFreeGroup (n + 1) →* ReducedFreeGroup n` killing the last
generator `of (Fin.last n)` and preserving `of i.castSucc ↦ of i`. -/
def killLast (n : ℕ) : ReducedFreeGroup (n + 1) →* ReducedFreeGroup n :=
  lift (Fin.lastCases 1 of) fun i _ ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.lastCases_last]
      exact Commute.one_right _
    · rw [Fin.lastCases_castSucc]
      exact commute_conj_of j _

/-- Definitional formula for `killLast n`. -/
lemma killLast_def (n : ℕ) :
    killLast n = lift (Fin.lastCases 1 of) (fun i _ ↦ by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Fin.lastCases_last]
        exact Commute.one_right _
      · rw [Fin.lastCases_castSucc]
        exact commute_conj_of j _) :=
  (rfl)

/-- `killLast n` sends `of i.castSucc` to `of i`. -/
@[simp, grind =]
theorem killLast_of_castSucc (n : ℕ) (i : Fin n) : killLast n (of i.castSucc) = of i := by
  rw [killLast_def, lift_of, Fin.lastCases_castSucc]

/-- `killLast n` sends the last generator `of (Fin.last n)` to `1`. -/
@[simp, grind =]
theorem killLast_of_last (n : ℕ) : killLast n (of (Fin.last n)) = 1 := by
  rw [killLast_def, lift_of, Fin.lastCases_last]

/-- `killLast n` is a left inverse to `castSucc n` as a group homomorphism. -/
@[simp]
theorem killLast_comp_castSucc (n : ℕ) :
    (killLast n).comp (castSucc n) = MonoidHom.id (ReducedFreeGroup n) := by
  apply hom_ext
  intro i
  simp

/-- Applying `killLast n` after `castSucc n` returns the original element. -/
@[simp, grind =]
theorem killLast_castSucc (n : ℕ) (g : ReducedFreeGroup n) : killLast n (castSucc n g) = g :=
  DFunLike.congr_fun (killLast_comp_castSucc n) g

/-- The kernel of `killLast n` is the normal closure of the last generator `{of (Fin.last n)}`. -/
theorem ker_killLast_eq_normalClosure (n : ℕ) :
    (killLast n).ker =
      Subgroup.normalClosure ({of (Fin.last n)} : Set (ReducedFreeGroup (n + 1))) := by
  set N : Subgroup (ReducedFreeGroup (n + 1)) := Subgroup.normalClosure ({of (Fin.last n)} : Set _)
  refine le_antisymm ?_ (Subgroup.normalClosure_le_normal ?_)
  · intro g hg
    have hcomp : ((QuotientGroup.mk' N).comp (castSucc n)).comp (killLast n) =
        QuotientGroup.mk' N := by
      apply hom_ext
      intro j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, killLast_of_last, map_one, map_one]
        symm
        exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
      · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, killLast_of_castSucc, castSucc_of]
    have hq := DFunLike.congr_fun hcomp g
    rw [MonoidHom.comp_apply, MonoidHom.mem_ker.mp hg, map_one] at hq
    exact (QuotientGroup.eq_one_iff g).mp hq.symm
  · rintro _ rfl
    exact killLast_of_last n

/-- Any two elements of `(killLast n).ker` commute in `ReducedFreeGroup (n + 1)`. -/
theorem commute_of_mem_ker_killLast {n : ℕ} {a b : ReducedFreeGroup (n + 1)}
    (ha : a ∈ (killLast n).ker) (hb : b ∈ (killLast n).ker) : Commute a b := by
  rw [ker_killLast_eq_normalClosure] at ha hb
  exact commute_of_mem_normalClosure_of (Fin.last n) ha hb

/-- Every element `g : ReducedFreeGroup (n + 1)` factors as `k * castSucc n (killLast n g)` for
some `k ∈ (killLast n).ker`. -/
theorem eq_mul_castSucc_killLast (n : ℕ) (g : ReducedFreeGroup (n + 1)) :
    ∃ k ∈ (killLast n).ker, g = k * castSucc n (killLast n g) :=
  ⟨g * (castSucc n (killLast n g))⁻¹, by simp [MonoidHom.mem_ker], by group⟩

end CastSuccAndKillLast

/-! ### 4. Ordered Generator Product and Basis-Conjugating Automorphism Descent -/

section OrderedProdAndDescent

/-- The ordered product `of 0 * of 1 * ⋯ * of (n - 1)` in `ReducedFreeGroup n`. -/
def orderedGenProd (n : ℕ) : ReducedFreeGroup n :=
  ((List.finRange n).map of).prod

/-- Definitional formula for `orderedGenProd n`. -/
lemma orderedGenProd_def (n : ℕ) : orderedGenProd n = ((List.finRange n).map of).prod :=
  (rfl)

/-- On zero generators, `orderedGenProd 0` is `1`. -/
@[simp, grind =]
theorem orderedGenProd_zero : orderedGenProd 0 = 1 :=
  rfl

/-- Right-appending recurrence `orderedGenProd (n + 1) = castSucc n (orderedGenProd n) *
of (Fin.last n)`. -/
theorem orderedGenProd_succ (n : ℕ) :
    orderedGenProd (n + 1) = castSucc n (orderedGenProd n) * of (Fin.last n) := by
  simp [orderedGenProd_def, List.finRange_succ_last, map_list_prod, List.map_map,
    Function.comp_def, castSucc_of]

/-- Descent of a basis-conjugating automorphism `φ : MulAut (FreeGroup (Fin n))` (sending each
generator `FreeGroup.of i` to a conjugate of `FreeGroup.of (π i)` for some permutation `π`) to an
automorphism of `ReducedFreeGroup n`. -/
def descendBasisConjAut {n : ℕ} (φ : MulAut (FreeGroup (Fin n)))
    (hφ : ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n,
      ∃ w : FreeGroup (Fin n), φ (FreeGroup.of i) = w * FreeGroup.of (π i) * w⁻¹) :
    MulAut (ReducedFreeGroup n) :=
  QuotientGroup.congr (relNormal n) (relNormal n) φ <| by
    have haux : ∀ (ψ : MulAut (FreeGroup (Fin n))),
        (∃ π : Equiv.Perm (Fin n), ∀ i : Fin n,
          ∃ w : FreeGroup (Fin n), ψ (FreeGroup.of i) = w * FreeGroup.of (π i) * w⁻¹) →
        relNormal n ≤ (relNormal n).comap ψ.toMonoidHom := by
      rintro ψ ⟨π, hπ⟩
      change Subgroup.normalClosure (relSet n) ≤ (relNormal n).comap ψ.toMonoidHom
      refine Subgroup.normalClosure_le_normal ?_
      rintro x ⟨i, v, rfl⟩
      obtain ⟨w, hw⟩ := hπ i
      rw [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, ← mk_eq_one_iff,
        map_commutatorElement, map_mul, map_mul, map_inv, hw, map_commutatorElement,
        commutatorElement_eq_one_iff_commute]
      have h1 : mk n (ψ v * (w * FreeGroup.of (π i) * w⁻¹) * (ψ v)⁻¹) =
          mk n (ψ v * w) * of (π i) * (mk n (ψ v * w))⁻¹ := by
        simp [of_def, mul_assoc]
      have h2 : mk n (w * FreeGroup.of (π i) * w⁻¹) = mk n w * of (π i) * (mk n w)⁻¹ := by
        simp [of_def, mul_assoc]
      rw [h1, h2]
      exact commute_conj_of_conj_of (π i) (mk n (ψ v * w)) (mk n w)
    have hsymm : ∃ π' : Equiv.Perm (Fin n), ∀ j : Fin n,
        ∃ w' : FreeGroup (Fin n), φ.symm (FreeGroup.of j) = w' * FreeGroup.of (π' j) * w'⁻¹ := by
      obtain ⟨π, hπ⟩ := hφ
      refine ⟨π.symm, fun j ↦ ?_⟩
      obtain ⟨w, hw⟩ := hπ (π.symm j)
      rw [Equiv.apply_symm_apply] at hw
      refine ⟨(φ.symm w)⁻¹, ?_⟩
      have himg := congrArg φ.symm hw
      rw [MulEquiv.symm_apply_apply, map_mul, map_mul, map_inv] at himg
      rw [inv_inv]
      calc
        φ.symm (FreeGroup.of j)
          = (φ.symm w)⁻¹ * (φ.symm w * φ.symm (FreeGroup.of j) * (φ.symm w)⁻¹) * φ.symm w := by
            group
        _ = (φ.symm w)⁻¹ * FreeGroup.of (π.symm j) * φ.symm w := by rw [← himg]
    refine le_antisymm (Subgroup.map_le_iff_le_comap.mpr (haux φ hφ)) fun x hx ↦ ?_
    exact ⟨φ.symm x, haux φ.symm hsymm hx, by simp⟩

/-- `descendBasisConjAut φ hφ` acts on quotient classes `mk n x` by applying `φ` before `mk n`. -/
@[simp]
theorem descendBasisConjAut_mk {n : ℕ} (φ : MulAut (FreeGroup (Fin n)))
    (hφ : ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n,
      ∃ w : FreeGroup (Fin n), φ (FreeGroup.of i) = w * FreeGroup.of (π i) * w⁻¹)
    (x : FreeGroup (Fin n)) :
    descendBasisConjAut φ hφ (mk n x) = mk n (φ x) :=
  rfl

end OrderedProdAndDescent

end ReducedFreeGroup
