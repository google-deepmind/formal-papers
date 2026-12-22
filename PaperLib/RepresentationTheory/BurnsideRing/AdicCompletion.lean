module

public import PaperLib.RepresentationTheory.BurnsideRing.Multiplication
public import Mathlib.RingTheory.AdicCompletion.Algebra

/-!
# $\ker(\varepsilon)$-Adic Completion of Augmented Rings and the Burnside Ring

This module develops the $\ker(\varepsilon)$-adic completion of a commutative ring $B$ equipped
with a ring homomorphism $\varepsilon : B \to+* A$ into a semiring $A$, together with its
specialization to the Burnside ring $A(G)$ of a finite group $G$ at the augmentation ideal
$I(G) = \ker(\Phi_{\{1\}})$:

1. **Levelwise $\ker(\varepsilon)$-adic quotients and transitions (`RingHom.AdicQuotient`,
   `RingHom.adicTransition`)**: the quotient rings $B / \ker(\varepsilon)^n$ and canonical
   transition ring homomorphisms
   $\pi_{m, n} : B / \ker(\varepsilon)^n \to+* B / \ker(\varepsilon)^m$ ($m \le n$), satisfying
   $\pi_{n, n} = \mathrm{id}$ and $\pi_{k, m} \circ \pi_{m, n} = \pi_{k, n}$.
2. **Coherent-sequence $\ker(\varepsilon)$-adic completion (`RingHom.AdicCompletion`,
   `RingHom.toAdicCompletion`, `RingHom.adicCompletionRingEquiv`)**: the subring of coherent
   sequences in $\prod_{n \in \mathbb{N}} B / \ker(\varepsilon)^n$, the canonical completion ring
   homomorphism $j_\varepsilon : B \to+* \widehat{B}_{\ker(\varepsilon)}$ with kernel
   $\bigcap_{n \in \mathbb{N}} \ker(\varepsilon)^n$, and the canonical ring isomorphism identifying
   `RingHom.AdicCompletion ε` with Mathlib's module-theoretic `AdicCompletion (RingHom.ker ε) B`.
3. **Burnside augmentation ideal and $I(G)$-adic completion (`BurnsideRing.augmentationIdeal`,
   `BurnsideRing.AdicCompletion`, `BurnsideRing.adicCompletionRingEquiv`)**: the augmentation ideal
   $I(G) = \ker(\Phi_{\{1\}}) \trianglelefteq A(G)$, properness $I(G) \ne \top$, non-vanishing
   $I(G) \ne \bot$ on nontrivial finite groups, the $I(G)$-adic completion
   $\widehat{A(G)}_{I(G)}$ with kernel $\bigcap_{n \in \mathbb{N}} I(G)^n$, and the canonical ring
   isomorphism with `_root_.AdicCompletion (BurnsideRing.augmentationIdeal G) (BurnsideRing G)`.

## Main declarations

- `RingHom.AdicQuotient`, `RingHom.adicTransition`, `RingHom.adicTransition_refl`,
  `RingHom.adicTransition_comp`: levelwise $\ker(\varepsilon)$-power quotients and coherent
  transition ring homomorphisms.
- `RingHom.AdicCompletion`, `RingHom.toAdicCompletion`, `RingHom.ker_toAdicCompletion_eq_iInf`:
  the $\ker(\varepsilon)$-adic completion subring, canonical completion homomorphism, and
  intersection-of-powers kernel formula.
- `RingHom.adicQuotientRingEquiv`, `RingHom.adicCompletionRingEquiv`,
  `RingHom.adicCompletionRingEquiv_toAdicCompletion`: levelwise and global ring isomorphisms with
  `_root_.AdicCompletion (RingHom.ker ε) B` compatible with the canonical completion maps.
- `BurnsideRing.augmentationIdeal`, `BurnsideRing.augmentationIdeal_ne_top`,
  `BurnsideRing.augmentationIdeal_ne_bot`, `BurnsideRing.AdicCompletion`,
  `BurnsideRing.toAdicCompletion`, `BurnsideRing.ker_toAdicCompletion_eq_iInf`,
  `BurnsideRing.adicCompletionRingEquiv`: Burnside augmentation ideal $I(G)$ and $I(G)$-adic
  completion of $A(G)$.
-/

@[expose] public section

section AugmentedAdicCompletion

namespace RingHom

variable {B A : Type*} [CommRing B] [Semiring A]

/-- The $n$-th $\ker(\varepsilon)$-adic quotient ring $B / \ker(\varepsilon)^n$ of a commutative
ring $B$ along a ring homomorphism $\varepsilon : B \to+* A$. -/
abbrev AdicQuotient (ε : B →+* A) (n : ℕ) : Type _ :=
  B ⧸ (RingHom.ker ε) ^ n

/-- For $m \le n$, the canonical $\ker(\varepsilon)$-adic transition ring homomorphism
$\pi_{m, n} : B / \ker(\varepsilon)^n \to+* B / \ker(\varepsilon)^m$. -/
def adicTransition (ε : B →+* A) {m n : ℕ} (hle : m ≤ n) :
    AdicQuotient ε n →+* AdicQuotient ε m :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right hle)

/-- Unfolding `RingHom.adicTransition`. -/
lemma adicTransition_def (ε : B →+* A) {m n : ℕ} (hle : m ≤ n) :
    adicTransition ε hle = Ideal.Quotient.factor (Ideal.pow_le_pow_right hle) :=
  rfl

/-- Evaluating `RingHom.adicTransition` on the residue class of $b \in B$ modulo
$\ker(\varepsilon)^n$ produces its residue class modulo $\ker(\varepsilon)^m$. -/
@[simp, grind =]
lemma adicTransition_mk (ε : B →+* A) {m n : ℕ} (hle : m ≤ n) (b : B) :
    adicTransition ε hle (Ideal.Quotient.mk (RingHom.ker ε ^ n) b) =
      Ideal.Quotient.mk (RingHom.ker ε ^ m) b :=
  rfl

/-- The transition homomorphism $\pi_{n, n}$ at equal indices is the identity on
$B / \ker(\varepsilon)^n$. -/
@[simp, grind =]
theorem adicTransition_refl (ε : B →+* A) (n : ℕ) (x : AdicQuotient ε n) :
    adicTransition ε (le_refl n) x = x := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

/-- Compatibility of $\ker(\varepsilon)$-adic transition homomorphisms on elements:
$\pi_{k, m}(\pi_{m, n}(x)) = \pi_{k, n}(x)$ for $k \le m \le n$. -/
@[simp, grind =]
theorem adicTransition_comp (ε : B →+* A) {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n)
    (x : AdicQuotient ε n) :
    adicTransition ε hkm (adicTransition ε hmn x) =
      adicTransition ε (hkm.trans hmn) x := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

/-- Bundled composition law $\pi_{k, m} \circ \pi_{m, n} = \pi_{k, n}$ for $k \le m \le n$. -/
theorem adicTransition_comp_hom (ε : B →+* A) {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    (adicTransition ε hkm).comp (adicTransition ε hmn) =
      adicTransition ε (hkm.trans hmn) := by
  ext x
  exact adicTransition_comp ε hkm hmn x

/-- The $\ker(\varepsilon)$-adic completion $\widehat{B}_{\ker(\varepsilon)} =
\varprojlim_n B / \ker(\varepsilon)^n$, realized as the subring of coherent sequences in
$\prod_{n \in \mathbb{N}} B / \ker(\varepsilon)^n$. -/
def AdicCompletion (ε : B →+* A) : Subring (∀ n : ℕ, AdicQuotient ε n) where
  carrier := {x | ∀ ⦃m n : ℕ⦄ (hle : m ≤ n), adicTransition ε hle (x n) = x m}
  mul_mem' hx hy _ _ hle := by simp [hx hle, hy hle]
  one_mem' _ _ hle := by simp
  add_mem' hx hy _ _ hle := by simp [hx hle, hy hle]
  zero_mem' _ _ hle := by simp
  neg_mem' hx _ _ hle := by simp [hx hle]

/-- Unfolding the carrier of `RingHom.AdicCompletion`. -/
lemma adicCompletion_def (ε : B →+* A) :
    (AdicCompletion ε : Set (∀ n : ℕ, AdicQuotient ε n)) =
      {x | ∀ ⦃m n : ℕ⦄ (hle : m ≤ n), adicTransition ε hle (x n) = x m} :=
  rfl

/-- A sequence $x \in \prod_{n \in \mathbb{N}} B / \ker(\varepsilon)^n$ belongs to
`RingHom.AdicCompletion ε` if and only if $\pi_{m, n}(x_n) = x_m$ for all $m \le n$. -/
@[simp, grind =]
lemma mem_adicCompletion_iff (ε : B →+* A) {x : ∀ n : ℕ, AdicQuotient ε n} :
    x ∈ AdicCompletion ε ↔ ∀ ⦃m n : ℕ⦄ (hle : m ≤ n), adicTransition ε hle (x n) = x m :=
  Iff.rfl

/-- Canonical completion ring homomorphism $j_\varepsilon : B \to+* \widehat{B}_{\ker(\varepsilon)}$
sending $b \in B$ to the coherent sequence $(b \bmod \ker(\varepsilon)^n)_{n \in \mathbb{N}}$. -/
def toAdicCompletion (ε : B →+* A) : B →+* AdicCompletion ε where
  toFun b := ⟨fun n ↦ Ideal.Quotient.mk (RingHom.ker ε ^ n) b, fun _ _ _ ↦ rfl⟩
  map_one' := by ext n; rfl
  map_mul' _ _ := by ext n; rfl
  map_zero' := by ext n; rfl
  map_add' _ _ := by ext n; rfl

/-- Unfolding `RingHom.toAdicCompletion` on $b \in B$. -/
lemma toAdicCompletion_def (ε : B →+* A) (b : B) :
    toAdicCompletion ε b = ⟨fun n ↦ Ideal.Quotient.mk (RingHom.ker ε ^ n) b, fun _ _ _ ↦ rfl⟩ :=
  rfl

/-- The $n$-th coordinate of `RingHom.toAdicCompletion ε b` is $b \bmod \ker(\varepsilon)^n$. -/
@[simp, grind =]
lemma val_toAdicCompletion_apply (ε : B →+* A) (b : B) (n : ℕ) :
    (toAdicCompletion ε b).val n = Ideal.Quotient.mk (RingHom.ker ε ^ n) b :=
  rfl

/-- The kernel of $j_\varepsilon : B \to+* \widehat{B}_{\ker(\varepsilon)}$ equals
$\bigcap_{n \in \mathbb{N}} \ker(\varepsilon)^n$. -/
theorem ker_toAdicCompletion_eq_iInf (ε : B →+* A) :
    RingHom.ker (toAdicCompletion ε) = ⨅ n : ℕ, (RingHom.ker ε) ^ n := by
  ext b
  simp [RingHom.mem_ker, toAdicCompletion, Subtype.ext_iff, funext_iff,
    Ideal.Quotient.eq_zero_iff_mem]

/-- An element $b \in B$ lies in $\ker(j_\varepsilon)$ if and only if $b \in \ker(\varepsilon)^n$
for every $n \in \mathbb{N}$. -/
@[grind =]
lemma mem_ker_toAdicCompletion_iff (ε : B →+* A) {b : B} :
    b ∈ RingHom.ker (toAdicCompletion ε) ↔ ∀ n : ℕ, b ∈ (RingHom.ker ε) ^ n := by
  rw [ker_toAdicCompletion_eq_iInf, Ideal.mem_iInf]

/-- Levelwise quotient ring isomorphism identifying $B / \ker(\varepsilon)^n$ with the
module-theoretic quotient $B / (\ker(\varepsilon)^n \cdot \top)$. -/
def adicQuotientRingEquiv (ε : B →+* A) (n : ℕ) :
    AdicQuotient ε n ≃+* (B ⧸ (RingHom.ker ε ^ n • ⊤ : Ideal B)) :=
  Ideal.quotEquivOfEq (by rw [Ideal.smul_eq_mul, Ideal.mul_top])

/-- Unfolding `RingHom.adicQuotientRingEquiv`. -/
lemma adicQuotientRingEquiv_def (ε : B →+* A) (n : ℕ) :
    adicQuotientRingEquiv ε n =
      Ideal.quotEquivOfEq (by rw [Ideal.smul_eq_mul, Ideal.mul_top]) :=
  rfl

/-- Applying `RingHom.adicQuotientRingEquiv` to $b \bmod \ker(\varepsilon)^n$ preserves the
representative $b$. -/
@[grind =]
lemma adicQuotientRingEquiv_apply_mk (ε : B →+* A) (n : ℕ) (b : B) :
    adicQuotientRingEquiv ε n (Ideal.Quotient.mk (RingHom.ker ε ^ n) b) =
      Ideal.Quotient.mk (RingHom.ker ε ^ n • ⊤ : Ideal B) b :=
  rfl

/-- Applying the inverse of `RingHom.adicQuotientRingEquiv` to $b \bmod (\ker(\varepsilon)^n \cdot
\top)$ preserves the representative $b$. -/
@[grind =]
lemma adicQuotientRingEquiv_symm_apply_mk (ε : B →+* A) (n : ℕ) (b : B) :
    (adicQuotientRingEquiv ε n).symm
        (Ideal.Quotient.mk (RingHom.ker ε ^ n • ⊤ : Ideal B) b) =
      Ideal.Quotient.mk (RingHom.ker ε ^ n) b :=
  rfl

/-- Levelwise coherence of `RingHom.adicQuotientRingEquiv` on elements of
`RingHom.AdicCompletion ε`. -/
lemma adicQuotientRingEquiv_coherent (ε : B →+* A) (x : AdicCompletion ε)
    {m n : ℕ} (hmn : m ≤ n) :
    _root_.AdicCompletion.transitionMap (RingHom.ker ε) B hmn
      (adicQuotientRingEquiv ε n (x.val n)) =
      adicQuotientRingEquiv ε m (x.val m) := by
  have hx := x.property hmn
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← hx, ← hb, adicTransition_mk]
  rfl

/-- Levelwise coherence of `(RingHom.adicQuotientRingEquiv ε n).symm` on elements of
`_root_.AdicCompletion (RingHom.ker ε) B`. -/
lemma adicQuotientRingEquiv_symm_coherent (ε : B →+* A)
    (y : _root_.AdicCompletion (RingHom.ker ε) B) {m n : ℕ} (hmn : m ≤ n) :
    adicTransition ε hmn
      ((adicQuotientRingEquiv ε n).symm (_root_.AdicCompletion.eval (RingHom.ker ε) B n y)) =
      (adicQuotientRingEquiv ε m).symm (_root_.AdicCompletion.eval (RingHom.ker ε) B m y) := by
  have hy := LinearMap.congr_fun
    (_root_.AdicCompletion.transitionMap_comp_eval (RingHom.ker ε) B hmn) y
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (_root_.AdicCompletion.eval (RingHom.ker ε) B n y)
  have hb' : _root_.AdicCompletion.eval (RingHom.ker ε) B m y = Ideal.Quotient.mk _ b := by
    rw [← hy, LinearMap.comp_apply, ← hb]
    rfl
  rw [← hb, hb']
  rfl

/-- Canonical ring isomorphism identifying `RingHom.AdicCompletion ε` with Mathlib's
module-theoretic `_root_.AdicCompletion (RingHom.ker ε) B`. -/
noncomputable def adicCompletionRingEquiv (ε : B →+* A) :
    AdicCompletion ε ≃+* _root_.AdicCompletion (RingHom.ker ε) B where
  toFun x := ⟨fun n ↦ adicQuotientRingEquiv ε n (x.val n),
    fun hmn ↦ adicQuotientRingEquiv_coherent ε x hmn⟩
  invFun y := ⟨fun n ↦ (adicQuotientRingEquiv ε n).symm
      (_root_.AdicCompletion.eval (RingHom.ker ε) B n y),
    fun _ _ hmn ↦ adicQuotientRingEquiv_symm_coherent ε y hmn⟩
  left_inv x := by
    ext n
    exact (adicQuotientRingEquiv ε n).symm_apply_apply (x.val n)
  right_inv y := by
    ext n
    exact (adicQuotientRingEquiv ε n).apply_symm_apply
      (_root_.AdicCompletion.eval (RingHom.ker ε) B n y)
  map_mul' _ _ := by
    ext n
    exact map_mul (adicQuotientRingEquiv ε n) _ _
  map_add' _ _ := by
    ext n
    exact map_add (adicQuotientRingEquiv ε n) _ _

/-- Coordinatewise formula for `RingHom.adicCompletionRingEquiv`. -/
@[simp, grind =]
lemma val_adicCompletionRingEquiv_apply (ε : B →+* A) (x : AdicCompletion ε) (n : ℕ) :
    (adicCompletionRingEquiv ε x).val n = adicQuotientRingEquiv ε n (x.val n) :=
  rfl

/-- Coordinatewise formula for `(RingHom.adicCompletionRingEquiv ε).symm`. -/
@[simp, grind =]
lemma adicCompletionRingEquiv_symm_val (ε : B →+* A)
    (y : _root_.AdicCompletion (RingHom.ker ε) B) (n : ℕ) :
    ((adicCompletionRingEquiv ε).symm y).val n =
      (adicQuotientRingEquiv ε n).symm (_root_.AdicCompletion.eval (RingHom.ker ε) B n y) :=
  rfl

/-- Compatibility of `RingHom.adicCompletionRingEquiv` with the canonical completion maps
`RingHom.toAdicCompletion` and `_root_.AdicCompletion.of`. -/
@[simp, grind =]
theorem adicCompletionRingEquiv_toAdicCompletion (ε : B →+* A) (b : B) :
    adicCompletionRingEquiv ε (toAdicCompletion ε b) =
      _root_.AdicCompletion.of (RingHom.ker ε) B b := by
  ext n
  rfl

/-- Whenever the target semiring $A$ is nontrivial and $\ker(\varepsilon) \ne \top$ (in particular
whenever $A$ is nontrivial), `RingHom.AdicCompletion ε` is nontrivial. -/
theorem nontrivial_adicCompletion_of_nontrivial [Nontrivial A] (ε : B →+* A) :
    Nontrivial (AdicCompletion ε) := by
  refine ⟨⟨0, 1, fun h01 ↦ ?_⟩⟩
  have h1 : (0 : AdicQuotient ε 1) = 1 := congrFun (congrArg Subtype.val h01) 1
  have hmem : (1 : B) ∈ RingHom.ker ε := by
    have hpow : (1 : B) ∈ (RingHom.ker ε) ^ 1 :=
      (Ideal.Quotient.eq_zero_iff_mem.mp h1.symm)
    simpa only [pow_one] using hpow
  have hε : (1 : A) = 0 := by
    rw [← map_one ε]
    exact RingHom.mem_ker.mp hmem
  exact one_ne_zero hε

/-- Concrete positive and negative witnesses on the augmented product ring `ℤ × ℤ` equipped with
first-coordinate projection `RingHom.fst ℤ ℤ : ℤ × ℤ →+* ℤ`: constant residue sequences are
coherent, whereas a sequence jumping from `0` at level `1` to `1` at level `2` is not coherent. -/
theorem exists_mem_and_not_mem_adicCompletion_fst :
    (∃ x : ∀ n : ℕ, AdicQuotient (RingHom.fst ℤ ℤ) n,
        x ∈ AdicCompletion (RingHom.fst ℤ ℤ)) ∧
      ∃ y : ∀ n : ℕ, AdicQuotient (RingHom.fst ℤ ℤ) n,
        y ∉ AdicCompletion (RingHom.fst ℤ ℤ) := by
  refine ⟨⟨(toAdicCompletion (RingHom.fst ℤ ℤ) (1, 0)).val,
    (toAdicCompletion (RingHom.fst ℤ ℤ) (1, 0)).property⟩, ?_⟩
  refine ⟨fun n ↦ if n ≤ 1 then 0 else 1, fun hy ↦ ?_⟩
  have h12 : adicTransition (RingHom.fst ℤ ℤ) (by omega : 1 ≤ 2)
      ((fun n : ℕ ↦ if n ≤ 1 then (0 : AdicQuotient (RingHom.fst ℤ ℤ) n) else 1) 2) =
      (fun n : ℕ ↦ if n ≤ 1 then (0 : AdicQuotient (RingHom.fst ℤ ℤ) n) else 1) 1 :=
    hy (by omega : 1 ≤ 2)
  simp only [Nat.not_ofNat_le_one, ↓reduceIte, le_refl, map_one] at h12
  have hmem : ((1, 1) : ℤ × ℤ) ∈ (RingHom.ker (RingHom.fst ℤ ℤ)) ^ 1 :=
    Ideal.Quotient.eq_zero_iff_mem.mp h12
  rw [pow_one, RingHom.mem_ker, RingHom.coe_fst] at hmem
  exact one_ne_zero hmem

end RingHom

end AugmentedAdicCompletion

/-! ### Burnside augmentation ideal and $I(G)$-adic completion -/

section BurnsideRingAdicCompletion

namespace BurnsideRing

/-- The augmentation ideal $I(G) := \ker(\Phi_{\{1\}}) \trianglelefteq A(G)$ of the Burnside ring
of a finite group $G$ at the trivial-subgroup mark ring homomorphism. -/
noncomputable def augmentationIdeal (G : Type*) [Group G] [Finite G] :
    Ideal (BurnsideRing G) :=
  RingHom.ker (BurnsideRing.markRingHom (⊥ : OrbitType G))

/-- Unfolding `BurnsideRing.augmentationIdeal`. -/
lemma augmentationIdeal_def (G : Type*) [Group G] [Finite G] :
    augmentationIdeal G = RingHom.ker (BurnsideRing.markRingHom (⊥ : OrbitType G)) :=
  rfl

/-- An element $a \in A(G)$ lies in `BurnsideRing.augmentationIdeal G` if and only if
$\Phi_{\{1\}}(a) = 0$. -/
@[simp, grind =]
lemma mem_augmentationIdeal_iff {G : Type*} [Group G] [Finite G] (a : BurnsideRing G) :
    a ∈ augmentationIdeal G ↔ BurnsideRing.mark (⊥ : OrbitType G) a = 0 :=
  RingHom.mem_ker

/-- For every finite group $G$, the Burnside augmentation ideal $I(G)$ is a proper ideal of
$A(G)$. -/
theorem augmentationIdeal_ne_top (G : Type*) [Group G] [Finite G] :
    augmentationIdeal G ≠ ⊤ := by
  intro h
  have h1 : (1 : BurnsideRing G) ∈ augmentationIdeal G := h.symm ▸ Submodule.mem_top
  rw [mem_augmentationIdeal_iff, BurnsideRing.mark_one] at h1
  exact one_ne_zero h1

/-- When $G$ is a nontrivial finite group, the Burnside augmentation ideal $I(G)$ is nonzero. -/
theorem augmentationIdeal_ne_bot (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    augmentationIdeal G ≠ ⊥ := by
  classical
  intro h
  let x : BurnsideRing G := BurnsideRing.basis ⊥ - (Nat.card G : ℤ) • BurnsideRing.basis ⊤
  have hx_mem : x ∈ augmentationIdeal G := by
    rw [mem_augmentationIdeal_iff, map_sub, map_zsmul, ← BurnsideRing.one_def,
      BurnsideRing.mark_one, BurnsideRing.mark_basis, OrbitType.subconjugateCount_self,
      OrbitType.weylCard_bot]
    simp
  have hx_zero : x = 0 := Ideal.mem_bot.mp (h ▸ hx_mem)
  have hne : (⊥ : OrbitType G) ≠ ⊤ := fun hbt ↦ by
    rw [OrbitType.bot_def, OrbitType.top_def, OrbitType.mk_eq_mk_iff] at hbt
    exact Subgroup.not_isConjugate_bot_top hbt
  have hcoeff : x.coeff ⊥ = 1 := by
    rw [BurnsideRing.coeff_sub, BurnsideRing.coeff_zsmul, BurnsideRing.coeff_basis_self,
      BurnsideRing.coeff_basis, ite_eq_right_iff.mpr (fun htb ↦ (hne htb.symm).elim),
      mul_zero, sub_zero]
  rw [hx_zero, BurnsideRing.coeff_zero] at hcoeff
  exact one_ne_zero hcoeff.symm

/-- The $I(G)$-adic completion $\widehat{A(G)}_{I(G)}$ of the Burnside ring of a finite group $G$
at the trivial-subgroup mark ring homomorphism $\Phi_{\{1\}}$. -/
noncomputable abbrev AdicCompletion (G : Type*) [Group G] [Finite G] :=
  RingHom.AdicCompletion (BurnsideRing.markRingHom (⊥ : OrbitType G))

/-- Canonical completion ring homomorphism $A(G) \to+* \widehat{A(G)}_{I(G)}$ on the Burnside ring
of a finite group $G$. -/
noncomputable def toAdicCompletion (G : Type*) [Group G] [Finite G] :
    BurnsideRing G →+* BurnsideRing.AdicCompletion G :=
  RingHom.toAdicCompletion (BurnsideRing.markRingHom (⊥ : OrbitType G))

/-- Unfolding `BurnsideRing.toAdicCompletion`. -/
lemma toAdicCompletion_def (G : Type*) [Group G] [Finite G] :
    BurnsideRing.toAdicCompletion G =
      RingHom.toAdicCompletion (BurnsideRing.markRingHom (⊥ : OrbitType G)) :=
  rfl

/-- Evaluating the $n$-th coordinate of `BurnsideRing.toAdicCompletion G a` yields the residue
class of $a$ modulo $I(G)^n$. -/
@[simp, grind =]
lemma val_toAdicCompletion_apply (G : Type*) [Group G] [Finite G]
    (a : BurnsideRing G) (n : ℕ) :
    (BurnsideRing.toAdicCompletion G a).val n =
      Ideal.Quotient.mk (augmentationIdeal G ^ n) a :=
  rfl

/-- The kernel of `BurnsideRing.toAdicCompletion G` is $\bigcap_{n \in \mathbb{N}} I(G)^n$. -/
theorem ker_toAdicCompletion_eq_iInf (G : Type*) [Group G] [Finite G] :
    RingHom.ker (BurnsideRing.toAdicCompletion G) = ⨅ n : ℕ, augmentationIdeal G ^ n :=
  RingHom.ker_toAdicCompletion_eq_iInf (BurnsideRing.markRingHom (⊥ : OrbitType G))

/-- Canonical ring isomorphism identifying `BurnsideRing.AdicCompletion G` with Mathlib's
`_root_.AdicCompletion` of `BurnsideRing G` at `BurnsideRing.augmentationIdeal G`. -/
noncomputable def adicCompletionRingEquiv (G : Type*) [Group G] [Finite G] :
    BurnsideRing.AdicCompletion G ≃+*
      _root_.AdicCompletion (augmentationIdeal G) (BurnsideRing G) :=
  RingHom.adicCompletionRingEquiv (BurnsideRing.markRingHom (⊥ : OrbitType G))

/-- Unfolding `BurnsideRing.adicCompletionRingEquiv`. -/
lemma adicCompletionRingEquiv_def (G : Type*) [Group G] [Finite G] :
    BurnsideRing.adicCompletionRingEquiv G =
      RingHom.adicCompletionRingEquiv (BurnsideRing.markRingHom (⊥ : OrbitType G)) :=
  rfl

/-- Coordinatewise formula for `BurnsideRing.adicCompletionRingEquiv`. -/
@[simp, grind =]
lemma val_adicCompletionRingEquiv_apply (G : Type*) [Group G] [Finite G]
    (x : BurnsideRing.AdicCompletion G) (n : ℕ) :
    (BurnsideRing.adicCompletionRingEquiv G x).val n =
      RingHom.adicQuotientRingEquiv (BurnsideRing.markRingHom (⊥ : OrbitType G)) n (x.val n) :=
  rfl

/-- Coordinatewise formula for `(BurnsideRing.adicCompletionRingEquiv G).symm`. -/
@[simp, grind =]
lemma adicCompletionRingEquiv_symm_val (G : Type*) [Group G] [Finite G]
    (y : _root_.AdicCompletion (augmentationIdeal G) (BurnsideRing G)) (n : ℕ) :
    ((BurnsideRing.adicCompletionRingEquiv G).symm y).val n =
      (RingHom.adicQuotientRingEquiv (BurnsideRing.markRingHom (⊥ : OrbitType G)) n).symm
        (_root_.AdicCompletion.eval (augmentationIdeal G) (BurnsideRing G) n y) :=
  rfl

/-- Compatibility of `BurnsideRing.adicCompletionRingEquiv` with `BurnsideRing.toAdicCompletion`
and `_root_.AdicCompletion.of`. -/
@[simp, grind =]
theorem adicCompletionRingEquiv_toAdicCompletion (G : Type*) [Group G] [Finite G]
    (a : BurnsideRing G) :
    BurnsideRing.adicCompletionRingEquiv G (BurnsideRing.toAdicCompletion G a) =
      _root_.AdicCompletion.of (augmentationIdeal G) (BurnsideRing G) a :=
  RingHom.adicCompletionRingEquiv_toAdicCompletion (BurnsideRing.markRingHom (⊥ : OrbitType G)) a

/-- Concrete ground witness on the non-abelian symmetric group $S_3$: the Burnside augmentation
ideal $I(S_3)$ is a nonzero proper ideal of $A(S_3)$. -/
theorem augmentationIdeal_ne_bot_and_ne_top_perm_fin3 :
    augmentationIdeal (Equiv.Perm (Fin 3)) ≠ ⊥ ∧
      augmentationIdeal (Equiv.Perm (Fin 3)) ≠ ⊤ :=
  ⟨augmentationIdeal_ne_bot (Equiv.Perm (Fin 3)),
    augmentationIdeal_ne_top (Equiv.Perm (Fin 3))⟩

end BurnsideRing

end BurnsideRingAdicCompletion
