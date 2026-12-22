module

public import PaperLib.InformationTheory.Coding.SubspaceCode
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import Mathlib.Algebra.Field.ZMod

import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Minimum-Distance Subspace Codes and Extremal Constant-Dimension Cardinality

This module develops minimum-distance subspace codes and the extremal cardinality $A_q(n, k, d)$
of constant-dimension subspace codes over finite fields:

1. **Minimum-distance subspace codes (`SubspaceCode.IsMinDistCode`)**: over any division ring
   $F$ and left $F$-vector space $V$, `IsMinDistCode d C` asserts that every pair of distinct
   subspaces $U, U' \in C$ satisfies $d \le d_S(U, U')$, equipped with definitional unfolding,
   monotonicity in $d$, subset heredity, empty/singleton cases, implication from
   `IsConstantDistCode`, invariance of `subspaceDist`, `IsConstantDimCode`, `IsConstantDistCode`,
   and `IsMinDistCode` under semilinear and linear equivalences, and the intersection-dimension
   and pairwise-disjointness characterizations `isMinDistCode_two_mul_sub_iff_finrank_inf_le` and
   `isMinDistCode_two_mul_iff_pairwise_disjoint`.
2. **Extremal constant-dimension code size (`SubspaceCode.maxCodeCard`)**: for a division ring $F$
   (typically a finite field of cardinality $q = |F|$) and finite-dimensional $F$-vector space
   $V$, `maxCodeCard F V k d` is the maximum cardinality $A_q(n, k, d)$ of a constant-dimension $k$
   subspace code in $V$ of minimum subspace distance at least $d$, with upper-bound and attainment
   API, distance anti-monotonicity, invariance under linear and semilinear equivalences, and
   parameter invariance `maxCodeCard_eq_of_card_eq_of_finrank_eq` showing `maxCodeCard F V k d`
   depends only on `Nat.card F`, `Module.finrank F V`, `k`, and `d`.
3. **Boundary and exact formulas**: the Grassmannian upper bound `maxCodeCard_le_qBinom`, exact
   evaluation `maxCodeCard_eq_qBinom_of_le_two` for $d \le 2$, vanishing
   `maxCodeCard_eq_zero_of_lt` when $\dim_F V < k$, non-emptiness `one_le_maxCodeCard` when
   $k \le \dim_F V$, the trivial-code threshold `maxCodeCard_eq_one_of_two_mul_sub_lt` when
   $2(\dim_F V - k) < d$, and concrete evaluation/separation witnesses on $\mathbb{F}_2^3$.

## Main declarations

* `SubspaceCode.IsMinDistCode`, `SubspaceCode.isMinDistCode_def`,
  `SubspaceCode.isMinDistCode_iff`, `SubspaceCode.IsMinDistCode.mono`,
  `SubspaceCode.IsMinDistCode.subset`, `SubspaceCode.isMinDistCode_of_subsingleton`,
  `SubspaceCode.isMinDistCode_empty`, `SubspaceCode.isMinDistCode_singleton`,
  `SubspaceCode.isMinDistCode_zero`, `SubspaceCode.IsMinDistCode.of_isConstantDistCode`,
  `SubspaceCode.subspaceDist_map_semilinear`, `SubspaceCode.IsConstantDimCode.map_semilinear`,
  `SubspaceCode.IsConstantDistCode.map_semilinear`, `SubspaceCode.IsMinDistCode.map_semilinear`,
  `SubspaceCode.IsMinDistCode.map`, `SubspaceCode.isMinDistCode_two_mul_sub_iff_finrank_inf_le`,
  `SubspaceCode.isMinDistCode_two_mul_iff_pairwise_disjoint`: minimum-distance subspace codes,
  semilinear and linear equivalence invariance, and intersection-dimension characterizations.
* `SubspaceCode.maxCodeCard`, `SubspaceCode.maxCodeCard_def`,
  `SubspaceCode.IsConstantDimCode.ncard_le_maxCodeCard`,
  `SubspaceCode.exists_isConstantDimCode_and_isMinDistCode_ncard_eq_maxCodeCard`,
  `SubspaceCode.maxCodeCard_eq_iff`, `SubspaceCode.maxCodeCard_anti_dist`,
  `SubspaceCode.maxCodeCard_congr_semilinear`, `SubspaceCode.maxCodeCard_congr`,
  `SubspaceCode.maxCodeCard_eq_of_card_eq_of_finrank_eq`: extremal constant-dimension code size
  $A_q(n, k, d)$ and field/space parameter invariance.
* `SubspaceCode.maxCodeCard_le_qBinom`, `SubspaceCode.maxCodeCard_eq_qBinom_of_le_two`,
  `SubspaceCode.maxCodeCard_eq_zero_of_lt`, `SubspaceCode.one_le_maxCodeCard`,
  `SubspaceCode.maxCodeCard_eq_one_of_two_mul_sub_lt`: Grassmannian upper bound, exact formula for
  $d \le 2$, and boundary characterizations.
* `SubspaceCode.maxCodeCard_zmod_two_fin_three_two_two`,
  `SubspaceCode.maxCodeCard_zmod_two_fin_three_two_four`,
  `SubspaceCode.maxCodeCard_zmod_two_fin_three_four_two`,
  `SubspaceCode.maxCodeCard_zmod_two_fin_three_two_four_lt_qBinom`: concrete binary evaluation and
  separation witnesses on $\mathbb{F}_2^3$.

## References

* Gianira N. Alfarano, Alessandro Neri, Beatrice Toesca, *Combinatorial constructions of
  Schubert subspace codes*, arXiv:2607.07479 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SubspaceCode

section MinDistCode

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- A set $C$ of $F$-subspaces of $V$ is a *minimum-distance $d$ subspace code* if every two
distinct subspaces $U, U' \in C$ satisfy $d \le d_S(U, U')$. -/
@[expose]
def IsMinDistCode (d : ℕ) (C : Set (Submodule F V)) : Prop :=
  ∀ U ∈ C, ∀ U' ∈ C, U ≠ U' → d ≤ subspaceDist U U'

/-- Definitional expansion of `SubspaceCode.IsMinDistCode`. -/
lemma isMinDistCode_def (d : ℕ) (C : Set (Submodule F V)) :
    IsMinDistCode d C ↔ ∀ U ∈ C, ∀ U' ∈ C, U ≠ U' → d ≤ subspaceDist U U' :=
  Iff.rfl

/-- Equivalence characterization of `SubspaceCode.IsMinDistCode`. -/
@[simp, grind =] lemma isMinDistCode_iff {d : ℕ} {C : Set (Submodule F V)} :
    IsMinDistCode d C ↔ ∀ U ∈ C, ∀ U' ∈ C, U ≠ U' → d ≤ subspaceDist U U' :=
  Iff.rfl

/-- Decreasing the minimum-distance threshold preserves `IsMinDistCode`. -/
lemma IsMinDistCode.mono {d₁ d₂ : ℕ} {C : Set (Submodule F V)}
    (hC : IsMinDistCode d₁ C) (hd : d₂ ≤ d₁) : IsMinDistCode d₂ C :=
  fun U hU U' hU' hne ↦ hd.trans (hC U hU U' hU' hne)

/-- Every subcode of a minimum-distance $d$ subspace code is a minimum-distance $d$ subspace
code. -/
lemma IsMinDistCode.subset {d : ℕ} {C₁ C₂ : Set (Submodule F V)}
    (hC : IsMinDistCode d C₂) (hsub : C₁ ⊆ C₂) : IsMinDistCode d C₁ :=
  fun U hU U' hU' hne ↦ hC U (hsub hU) U' (hsub hU') hne

/-- Any subsingleton subspace code vacuously satisfies `IsMinDistCode d`. -/
lemma isMinDistCode_of_subsingleton {d : ℕ} {C : Set (Submodule F V)}
    (hC : C.Subsingleton) : IsMinDistCode d C :=
  fun _ hU _ hU' hne ↦ False.elim (hne (hC hU hU'))

/-- The empty subspace code is vacuously a minimum-distance $d$ code for every $d$. -/
lemma isMinDistCode_empty (d : ℕ) :
    IsMinDistCode d (∅ : Set (Submodule F V)) := by simp

/-- Every singleton subspace code is vacuously a minimum-distance $d$ code for every $d$. -/
lemma isMinDistCode_singleton (d : ℕ) (U : Submodule F V) :
    IsMinDistCode d ({U} : Set (Submodule F V)) := by simp

/-- Every subspace code trivially has minimum subspace distance at least `0`. -/
lemma isMinDistCode_zero (C : Set (Submodule F V)) :
    IsMinDistCode 0 C :=
  fun _ _ _ _ _ ↦ Nat.zero_le _

/-- Every constant-distance $d$ subspace code has minimum distance at least $d$. -/
lemma IsMinDistCode.of_isConstantDistCode {d : ℕ} {C : Set (Submodule F V)}
    (hC : IsConstantDistCode d C) : IsMinDistCode d C :=
  fun U hU U' hU' hne ↦ (hC U hU U' hU' hne).ge

/-- For a constant-dimension $k$ subspace code $C$ in a finite-dimensional space $V$ and any
$t \le k$, $C$ has minimum subspace distance at least $2(k - t)$ if and only if every pair of
distinct codewords intersects in dimension at most $t$. -/
theorem isMinDistCode_two_mul_sub_iff_finrank_inf_le [FiniteDimensional F V]
    {k t : ℕ} {C : Set (Submodule F V)} (hdim : IsConstantDimCode k C) (ht : t ≤ k) :
    IsMinDistCode (2 * (k - t)) C ↔
      ∀ U ∈ C, ∀ U' ∈ C, U ≠ U' → Module.finrank F ↥(U ⊓ U') ≤ t := by
  rw [isMinDistCode_iff]
  refine ⟨fun h U hU U' hU' hne ↦ ?_, fun h U hU U' hU' hne ↦ ?_⟩
  · have hdist := h U hU U' hU' hne
    rw [subspaceDist_eq_two_mul_sub_of_finrank_eq (hdim U hU) (hdim U' hU')] at hdist
    have hle : Module.finrank F ↥(U ⊓ U') ≤ k := hdim U hU ▸ Submodule.finrank_mono inf_le_left
    omega
  · have hinf := h U hU U' hU' hne
    rw [subspaceDist_eq_two_mul_sub_of_finrank_eq (hdim U hU) (hdim U' hU')]
    omega

/-- A constant-dimension $k$ subspace code in a finite-dimensional space $V$ has minimum subspace
distance at least $2k$ if and only if its codewords are pairwise disjoint ($U \cap U' = \bot$ for
all distinct $U, U' \in C$). -/
theorem isMinDistCode_two_mul_iff_pairwise_disjoint [FiniteDimensional F V] {k : ℕ}
    {C : Set (Submodule F V)} (hdim : IsConstantDimCode k C) :
    IsMinDistCode (2 * k) C ↔ C.Pairwise Disjoint := by
  have h := isMinDistCode_two_mul_sub_iff_finrank_inf_le hdim (Nat.zero_le k)
  rw [Nat.sub_zero] at h
  rw [h]
  refine ⟨fun hinf U hU U' hU' hne ↦ ?_, fun hpair U hU U' hU' hne ↦ ?_⟩
  · rw [disjoint_iff, ← Submodule.finrank_eq_zero]
    exact Nat.eq_zero_of_le_zero (hinf U hU U' hU' hne)
  · have hdisj := hpair hU hU' hne
    rw [disjoint_iff] at hdisj
    rw [hdisj, finrank_bot]

end MinDistCode

section SemilinearMap

variable {F F' V W : Type*} [DivisionRing F] [DivisionRing F']
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F' W]

private lemma finrank_map_semilinear_eq {σ : F →+* F'} {σ' : F' →+* F}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] (e : V ≃ₛₗ[σ] W) (U : Submodule F V) :
    Module.finrank F' ↥(U.map e.toLinearMap) = Module.finrank F U := by
  have hlift := lift_rank_eq_of_equiv_equiv σ (e.submoduleMap U).toAddEquiv
    (RingHomInvPair.toRingEquiv σ σ').bijective
    (fun r x ↦ (e.submoduleMap U).map_smulₛₗ r x)
  have hnat := congrArg Cardinal.toNat hlift
  simpa only [Cardinal.toNat_lift, Module.finrank] using hnat.symm

/-- Grassmann subspace distance is invariant under semilinear equivalences over an invertible
ring homomorphism $\sigma : F \xrightarrow{\sim} F'$. -/
lemma subspaceDist_map_semilinear {σ : F →+* F'} {σ' : F' →+* F}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] (e : V ≃ₛₗ[σ] W)
    (U U' : Submodule F V) :
    subspaceDist (U.map e.toLinearMap) (U'.map e.toLinearMap) = subspaceDist U U' := by
  have hsup : U.map e.toLinearMap ⊔ U'.map e.toLinearMap = (U ⊔ U').map e.toLinearMap :=
    (Submodule.map_sup U U' e.toLinearMap).symm
  have hinf : U.map e.toLinearMap ⊓ U'.map e.toLinearMap = (U ⊓ U').map e.toLinearMap :=
    (Submodule.map_inf e.toLinearMap e.injective).symm
  rw [subspaceDist_def, subspaceDist_def, hsup, hinf,
    finrank_map_semilinear_eq e (U ⊔ U'), finrank_map_semilinear_eq e (U ⊓ U')]

/-- Constant-dimension subspace codes are preserved under semilinear equivalences. -/
lemma IsConstantDimCode.map_semilinear {σ : F →+* F'} {σ' : F' →+* F}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] {t : ℕ} {C : Set (Submodule F V)}
    (hC : IsConstantDimCode t C) (e : V ≃ₛₗ[σ] W) :
    IsConstantDimCode t ((Submodule.map e.toLinearMap) '' C) := by
  rintro _ ⟨U, hU, rfl⟩
  rw [isConstantDimCode_iff] at hC
  rw [finrank_map_semilinear_eq e U, hC U hU]

/-- Constant-distance subspace codes are preserved under semilinear equivalences. -/
lemma IsConstantDistCode.map_semilinear {σ : F →+* F'} {σ' : F' →+* F}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] {d : ℕ} {C : Set (Submodule F V)}
    (hC : IsConstantDistCode d C) (e : V ≃ₛₗ[σ] W) :
    IsConstantDistCode d ((Submodule.map e.toLinearMap) '' C) := by
  rintro _ ⟨U, hU, rfl⟩ _ ⟨U', hU', rfl⟩ hne
  rw [subspaceDist_map_semilinear e U U']
  exact hC U hU U' hU' fun h ↦ hne (congrArg _ h)

/-- Minimum-distance subspace codes are preserved under semilinear equivalences. -/
lemma IsMinDistCode.map_semilinear {σ : F →+* F'} {σ' : F' →+* F}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] {d : ℕ} {C : Set (Submodule F V)}
    (hC : IsMinDistCode d C) (e : V ≃ₛₗ[σ] W) :
    IsMinDistCode d ((Submodule.map e.toLinearMap) '' C) := by
  rintro _ ⟨U, hU, rfl⟩ _ ⟨U', hU', rfl⟩ hne
  rw [subspaceDist_map_semilinear e U U']
  exact hC U hU U' hU' fun h ↦ hne (congrArg _ h)

end SemilinearMap

section LinearMap

/-- Minimum-distance subspace codes are preserved under linear equivalences. -/
lemma IsMinDistCode.map {F V W : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {d : ℕ} {C : Set (Submodule F V)} (hC : IsMinDistCode d C) (e : V ≃ₗ[F] W) :
    IsMinDistCode d ((Submodule.map e.toLinearMap) '' C) :=
  hC.map_semilinear e

end LinearMap

section MaxCodeCard

private lemma finite_submodule {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] :
    Finite (Submodule F V) := by
  have : Finite V := Module.finite_of_finite F
  exact Finite.of_injective (SetLike.coe : Submodule F V → Set V) SetLike.coe_injective

private lemma bddAbove_maxCodeCard_set (F V : Type*) [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (k d : ℕ) :
    BddAbove {m : ℕ | ∃ C : Set (Submodule F V),
      IsConstantDimCode k C ∧ IsMinDistCode d C ∧ C.ncard = m} := by
  have : Finite (Submodule F V) := finite_submodule
  refine ⟨Nat.card (Submodule F V), fun _ ⟨C, _, _, hcard⟩ ↦ ?_⟩
  rw [← hcard, ← Set.ncard_univ (Submodule F V)]
  exact Set.ncard_le_ncard (Set.subset_univ C) Set.finite_univ

private lemma nonempty_maxCodeCard_set (F V : Type*) [DivisionRing F]
    [AddCommGroup V] [Module F V] (k d : ℕ) :
    {m : ℕ | ∃ C : Set (Submodule F V),
      IsConstantDimCode k C ∧ IsMinDistCode d C ∧ C.ncard = m}.Nonempty :=
  ⟨0, ∅, isConstantDimCode_empty k, isMinDistCode_empty d, Set.ncard_empty _⟩

/-- The extremal cardinality $A_q(n, k, d)$ of a constant-dimension $k$ subspace code in $V$
(over a division ring $F$, typically a finite field with $|F| = q$ and finite dimension
$\dim_F V = n$) of minimum subspace distance at least $d$. -/
@[expose]
noncomputable def maxCodeCard (F V : Type*) [DivisionRing F]
    [AddCommGroup V] [Module F V] (k d : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ C : Set (Submodule F V),
    IsConstantDimCode k C ∧ IsMinDistCode d C ∧ C.ncard = m}

/-- Definitional expansion of `SubspaceCode.maxCodeCard`. -/
lemma maxCodeCard_def (F V : Type*) [DivisionRing F]
    [AddCommGroup V] [Module F V] (k d : ℕ) :
    maxCodeCard F V k d =
      sSup {m : ℕ | ∃ C : Set (Submodule F V),
        IsConstantDimCode k C ∧ IsMinDistCode d C ∧ C.ncard = m} :=
  rfl

/-- Every constant-dimension $k$ subspace code of minimum distance at least $d$ has cardinality at
most `maxCodeCard F V k d`. -/
theorem IsConstantDimCode.ncard_le_maxCodeCard {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k d : ℕ}
    {C : Set (Submodule F V)} (hdim : IsConstantDimCode k C) (hdist : IsMinDistCode d C) :
    C.ncard ≤ maxCodeCard F V k d :=
  le_csSup (bddAbove_maxCodeCard_set F V k d) ⟨C, hdim, hdist, rfl⟩

/-- Over a finite division ring $F$ and finite-dimensional space $V$, there exists a
constant-dimension $k$ subspace code of minimum distance at least $d$ attaining
`maxCodeCard F V k d`. -/
theorem exists_isConstantDimCode_and_isMinDistCode_ncard_eq_maxCodeCard
    (F V : Type*) [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (k d : ℕ) :
    ∃ C : Set (Submodule F V),
      IsConstantDimCode k C ∧ IsMinDistCode d C ∧ C.ncard = maxCodeCard F V k d :=
  Nat.sSup_mem (nonempty_maxCodeCard_set F V k d) (bddAbove_maxCodeCard_set F V k d)

/-- Extremal characterization of `maxCodeCard F V k d = M`: attainment by a constant-dimension $k$,
minimum-distance $d$ code of cardinality $M$ together with the universal upper bound `≤ M`. -/
theorem maxCodeCard_eq_iff (F V : Type*) [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (k d M : ℕ) :
    maxCodeCard F V k d = M ↔
      (∃ C : Set (Submodule F V),
        IsConstantDimCode k C ∧ IsMinDistCode d C ∧ C.ncard = M) ∧
      (∀ C : Set (Submodule F V),
        IsConstantDimCode k C → IsMinDistCode d C → C.ncard ≤ M) := by
  constructor
  · rintro rfl
    exact ⟨exists_isConstantDimCode_and_isMinDistCode_ncard_eq_maxCodeCard F V k d,
      fun _ hdim hdist ↦ hdim.ncard_le_maxCodeCard hdist⟩
  · rintro ⟨⟨C, hdim, hdist, hcard⟩, hub⟩
    obtain ⟨C₀, hdim₀, hdist₀, hcard₀⟩ :=
      exists_isConstantDimCode_and_isMinDistCode_ncard_eq_maxCodeCard F V k d
    exact le_antisymm
      (hcard₀ ▸ hub C₀ hdim₀ hdist₀) (hcard ▸ hdim.ncard_le_maxCodeCard hdist)

/-- `maxCodeCard F V k d` is antitone in the minimum distance threshold $d$. -/
theorem maxCodeCard_anti_dist (F V : Type*) [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (k : ℕ) {d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) : maxCodeCard F V k d₂ ≤ maxCodeCard F V k d₁ := by
  obtain ⟨C, hdim, hdist, hcard⟩ :=
    exists_isConstantDimCode_and_isMinDistCode_ncard_eq_maxCodeCard F V k d₂
  exact hcard ▸ hdim.ncard_le_maxCodeCard (hdist.mono hd)

/-- `maxCodeCard` is invariant under semilinear equivalences over an invertible ring
homomorphism. -/
theorem maxCodeCard_congr_semilinear {F₁ F₂ V₁ V₂ : Type*}
    [DivisionRing F₁] [DivisionRing F₂]
    [AddCommGroup V₁] [Module F₁ V₁] [AddCommGroup V₂] [Module F₂ V₂]
    {σ : F₁ →+* F₂} {σ' : F₂ →+* F₁} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (e : V₁ ≃ₛₗ[σ] V₂) (k d : ℕ) :
    maxCodeCard F₁ V₁ k d = maxCodeCard F₂ V₂ k d := by
  rw [maxCodeCard_def, maxCodeCard_def]
  congr 1
  ext m
  refine ⟨fun ⟨C, hdim, hdist, hcard⟩ ↦ ?_, fun ⟨C, hdim, hdist, hcard⟩ ↦ ?_⟩
  · refine ⟨(Submodule.map e.toLinearMap) '' C,
      hdim.map_semilinear e, hdist.map_semilinear e, ?_⟩
    have hinj := Submodule.map_injective_of_injective e.injective
    rw [Set.ncard_image_of_injective C hinj, hcard]
  · refine ⟨(Submodule.map e.symm.toLinearMap) '' C,
      hdim.map_semilinear e.symm, hdist.map_semilinear e.symm, ?_⟩
    have hinj := Submodule.map_injective_of_injective e.symm.injective
    rw [Set.ncard_image_of_injective C hinj, hcard]

/-- `maxCodeCard` is invariant under linear equivalences. -/
theorem maxCodeCard_congr {F V W : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (e : V ≃ₗ[F] W) (k d : ℕ) :
    maxCodeCard F V k d = maxCodeCard F W k d :=
  maxCodeCard_congr_semilinear e k d

/-- Parameter invariance of $A_q(n, k, d)$: `maxCodeCard F₁ V₁ k d` depends only on the field
cardinality `Nat.card F₁` and ambient dimension `Module.finrank F₁ V₁`. -/
theorem maxCodeCard_eq_of_card_eq_of_finrank_eq {F₁ F₂ V₁ V₂ : Type*}
    [Field F₁] [Finite F₁] [Field F₂] [Finite F₂]
    [AddCommGroup V₁] [Module F₁ V₁] [FiniteDimensional F₁ V₁]
    [AddCommGroup V₂] [Module F₂ V₂] [FiniteDimensional F₂ V₂]
    (hF : Nat.card F₁ = Nat.card F₂) (hV : Module.finrank F₁ V₁ = Module.finrank F₂ V₂)
    (k d : ℕ) :
    maxCodeCard F₁ V₁ k d = maxCodeCard F₂ V₂ k d := by
  have : Fintype F₁ := Fintype.ofFinite F₁
  have : Fintype F₂ := Fintype.ofFinite F₂
  have hcard : Fintype.card F₁ = Fintype.card F₂ := by
    simpa only [Fintype.card_eq_nat_card] using hF
  let σ : F₁ ≃+* F₂ := FiniteField.ringEquivOfCardEq hcard
  let n : ℕ := Module.finrank F₁ V₁
  let e₁ : V₁ ≃ₗ[F₁] (Fin n → F₁) :=
    LinearEquiv.ofFinrankEq V₁ (Fin n → F₁) (by simp [n])
  let e₂ : (Fin n → F₂) ≃ₗ[F₂] V₂ :=
    LinearEquiv.ofFinrankEq (Fin n → F₂) V₂ (by simp [n, hV])
  have hinv₁ : RingHomInvPair (σ : F₁ →+* F₂) (σ.symm : F₂ →+* F₁) :=
    RingHomInvPair.of_ringEquiv σ
  have hinv₂ : RingHomInvPair (σ.symm : F₂ →+* F₁) (σ : F₁ →+* F₂) :=
    RingHomInvPair.of_ringEquiv_symm σ
  let e : V₁ ≃ₛₗ[(σ : F₁ →+* F₂)] V₂ :=
    { toFun := fun v ↦ e₂ (fun i ↦ σ (e₁ v i))
      invFun := fun w ↦ e₁.symm (fun i ↦ σ.symm (e₂.symm w i))
      map_add' := fun x y ↦ by
        have hadd : (fun i ↦ σ (e₁ (x + y) i)) =
            (fun i ↦ σ (e₁ x i)) + (fun i ↦ σ (e₁ y i)) := by
          ext i; simp [map_add]
        rw [hadd, map_add]
      map_smul' := fun c x ↦ by
        have hsmul : (fun i ↦ σ (e₁ (c • x) i)) =
            σ c • (fun i ↦ σ (e₁ x i)) := by
          ext i; simp [map_smul]
        rw [hsmul, map_smul]; rfl
      left_inv := fun x ↦ by
        dsimp only
        have hl : (fun i ↦ σ.symm (e₂.symm (e₂ (fun j ↦ σ (e₁ x j))) i)) = e₁ x := by
          ext i; simp
        rw [hl, e₁.symm_apply_apply]
      right_inv := fun w ↦ by
        dsimp only
        have hr : (fun i ↦ σ (e₁ (e₁.symm (fun j ↦ σ.symm (e₂.symm w j))) i)) = e₂.symm w := by
          ext i; simp
        rw [hr, e₂.apply_symm_apply] }
  exact maxCodeCard_congr_semilinear e k d

end MaxCodeCard

section BoundsAndExact

/-- The Grassmannian upper bound $A_q(n, k, d) \le \binom{n}{k}_q$: every constant-dimension $k$
subspace code in $V$ has cardinality at most the total number of $k$-dimensional subspaces of $V$.
-/
theorem maxCodeCard_le_qBinom (F V : Type*) [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (k d : ℕ) :
    maxCodeCard F V k d ≤ qBinom (Nat.card F) (Module.finrank F V) k := by
  have : Finite (Submodule F V) := finite_submodule
  obtain ⟨C, hdim, _, hcard⟩ :=
    exists_isConstantDimCode_and_isMinDistCode_ncard_eq_maxCodeCard F V k d
  let G : Set (Submodule F V) := {U : Submodule F V | Module.finrank F U = k}
  have hsub : C ⊆ G := fun U hU ↦ hdim U hU
  have hle : C.ncard ≤ G.ncard := Set.ncard_le_ncard hsub (Set.toFinite G)
  have hG : G.ncard = qBinom (Nat.card F) (Module.finrank F V) k := by
    rw [Set.ncard_def, ← Submodule.natCard_finrank_eq (F := F) (V := V) k]
    rfl
  exact hcard ▸ hle.trans_eq hG

/-- Exact value for minimum distance $d \le 2$: $A_q(n, k, d) = \binom{n}{k}_q$ for every
$k \in \mathbb{N}$ and every $d \le 2$ (including $k = 0$ and $k > \dim_F V$). -/
theorem maxCodeCard_eq_qBinom_of_le_two (F V : Type*) [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (k : ℕ) {d : ℕ} (hd : d ≤ 2) :
    maxCodeCard F V k d = qBinom (Nat.card F) (Module.finrank F V) k := by
  refine le_antisymm (maxCodeCard_le_qBinom F V k d) ?_
  let G : Set (Submodule F V) := {U : Submodule F V | Module.finrank F U = k}
  have hdim : IsConstantDimCode k G := fun U hU ↦ hU
  have hdist2 : IsMinDistCode 2 G := by
    intro U hU U' hU' hne
    have hlt : U ⊓ U' < U := by
      refine lt_of_le_of_ne inf_le_left fun heq ↦ hne ?_
      have hle : U ≤ U' := heq.symm.le.trans inf_le_right
      exact Submodule.eq_of_le_of_finrank_eq hle (hU.trans hU'.symm)
    have hfin_lt : Module.finrank F ↥(U ⊓ U') < k :=
      hU ▸ Submodule.finrank_lt_finrank_of_lt hlt
    rw [subspaceDist_eq_two_mul_sub_of_finrank_eq hU hU']
    omega
  have hG : G.ncard = qBinom (Nat.card F) (Module.finrank F V) k := by
    rw [Set.ncard_def, ← Submodule.natCard_finrank_eq (F := F) (V := V) k]
    rfl
  exact hG ▸ hdim.ncard_le_maxCodeCard (hdist2.mono hd)

/-- When $k > \dim_F V$, no $k$-dimensional subspace of $V$ exists, so `maxCodeCard F V k d = 0`. -/
theorem maxCodeCard_eq_zero_of_lt (F V : Type*) [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k : ℕ}
    (hk : Module.finrank F V < k) (d : ℕ) :
    maxCodeCard F V k d = 0 := by
  have hle := maxCodeCard_le_qBinom F V k d
  rw [qBinom_eq_zero_of_lt (Nat.card F) hk] at hle
  exact Nat.eq_zero_of_le_zero hle

/-- Whenever $k \le \dim_F V$, at least one $k$-dimensional subspace of $V$ exists, giving a
singleton code of size $1 \le$ `maxCodeCard F V k d` for every $d$. -/
theorem one_le_maxCodeCard (F V : Type*) [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k : ℕ}
    (hk : k ≤ Module.finrank F V) (d : ℕ) :
    1 ≤ maxCodeCard F V k d := by
  have hk_top : k ≤ Module.finrank F (⊤ : Submodule F V) := by simpa using hk
  obtain ⟨U, -, hU⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F V) hk_top
  have hdim : IsConstantDimCode k ({U} : Set (Submodule F V)) := fun W hW ↦ by
    rcases Set.mem_singleton_iff.mp hW with rfl
    exact hU
  have hdist : IsMinDistCode d ({U} : Set (Submodule F V)) := isMinDistCode_singleton d U
  simpa using hdim.ncard_le_maxCodeCard hdist

/-- When $k \le \dim_F V$ and $2(\dim_F V - k) < d$, any two distinct $k$-dimensional subspaces
intersect too largely to attain distance $d$, so `maxCodeCard F V k d = 1`. -/
theorem maxCodeCard_eq_one_of_two_mul_sub_lt (F V : Type*) [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k d : ℕ}
    (hk : k ≤ Module.finrank F V) (hd : 2 * (Module.finrank F V - k) < d) :
    maxCodeCard F V k d = 1 := by
  refine le_antisymm ?_ (one_le_maxCodeCard F V hk d)
  obtain ⟨C, hdim, hdist, hcard⟩ :=
    exists_isConstantDimCode_and_isMinDistCode_ncard_eq_maxCodeCard F V k d
  have hsub : C.Subsingleton := by
    intro U hU U' hU'
    by_contra hne
    have hdUU' : d ≤ subspaceDist U U' := hdist U hU U' hU' hne
    have hadd := subspaceDist_add_two_mul_finrank_inf U U'
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U U'
    have hle : Module.finrank F ↥(U ⊔ U') ≤ Module.finrank F V := Submodule.finrank_le (U ⊔ U')
    rw [hdim U hU, hdim U' hU'] at hadd hgrass
    omega
  have : Finite (Submodule F V) := finite_submodule
  exact hcard ▸ (Set.ncard_le_one (Set.toFinite C)).mpr hsub

end BoundsAndExact

section ConcreteWitnesses

/-- Concrete evaluation witness over $\mathbb{F}_2$: $A_2(3, 2, 2) = \binom{3}{2}_2 = 7$. -/
theorem maxCodeCard_zmod_two_fin_three_two_two :
    maxCodeCard (ZMod 2) (Fin 3 → ZMod 2) 2 2 = 7 := by
  rw [maxCodeCard_eq_qBinom_of_le_two (F := ZMod 2) (V := Fin 3 → ZMod 2) 2 (by decide),
    Nat.card_zmod, Module.finrank_fin_fun]
  exact (qBinom_symm (2 : ℕ) (by decide : 1 ≤ 3)).trans qBinom_two_three_one

/-- Concrete separation witness over $\mathbb{F}_2$: increasing the minimum subspace distance to
$d = 4$ forces $A_2(3, 2, 4) = 1$. -/
theorem maxCodeCard_zmod_two_fin_three_two_four :
    maxCodeCard (ZMod 2) (Fin 3 → ZMod 2) 2 4 = 1 :=
  maxCodeCard_eq_one_of_two_mul_sub_lt (ZMod 2) (Fin 3 → ZMod 2)
    (by simp) (by simp)

/-- Concrete vanishing witness over $\mathbb{F}_2$: $A_2(3, 4, 2) = 0$. -/
theorem maxCodeCard_zmod_two_fin_three_four_two :
    maxCodeCard (ZMod 2) (Fin 3 → ZMod 2) 4 2 = 0 :=
  maxCodeCard_eq_zero_of_lt (ZMod 2) (Fin 3 → ZMod 2) (by simp) 2

/-- Strict separation witness over $\mathbb{F}_2$: $A_2(3, 2, 4) = 1 < 7 = \binom{3}{2}_2$. -/
theorem maxCodeCard_zmod_two_fin_three_two_four_lt_qBinom :
    maxCodeCard (ZMod 2) (Fin 3 → ZMod 2) 2 4 <
      qBinom (Nat.card (ZMod 2)) (Module.finrank (ZMod 2) (Fin 3 → ZMod 2)) 2 := by
  rw [maxCodeCard_zmod_two_fin_three_two_four,
    ← maxCodeCard_eq_qBinom_of_le_two (ZMod 2) (Fin 3 → ZMod 2) 2 (d := 2) le_rfl,
    maxCodeCard_zmod_two_fin_three_two_two]
  decide

end ConcreteWitnesses

end SubspaceCode
