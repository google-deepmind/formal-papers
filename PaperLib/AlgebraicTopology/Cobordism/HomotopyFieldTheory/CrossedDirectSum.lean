module

public import PaperLib.AlgebraicTopology.Cobordism.HomotopyFieldTheory.CrossedGroupAlgebra

import TauCeti.Algebra.MonoidAlgebra.Basic

/-!
# Rescaled Direct Sums of Crossed $G$-Algebras and the Untwisted Group Algebra $K[G]$

This module constructs Turaev's binary and finite $S$-indexed rescaled direct sums of crossed
$G$-algebras (`PaperLib.CrossedGroupAlgebra.prod` and `PaperLib.CrossedGroupAlgebra.pi`), proves
preservation of nondegeneracy under unit rescaling weights $\lambda_s \in K^\times$, and
establishes the canonical untwisted crossed $G$-algebra structure on the group algebra $K[G]$
(`MonoidAlgebra K G`) together with concrete non-abelian $S_3$ and degenerate rescaled
realizations.

## Main definitions

* `PaperLib.CrossedGroupAlgebra.prod`: binary rescaled direct sum of crossed $G$-algebras on
  $L_1 \times L_2$ with pairing weights $\lambda_1, \lambda_2 \in K$.
* `PaperLib.CrossedGroupAlgebra.piAct`, `PaperLib.CrossedGroupAlgebra.pi`: finite $S$-indexed
  rescaled direct sum of crossed $G$-algebras on $\prod_{s \in S} L^{(s)}$ with pairing weights
  $\lambda : S \to K$.
* `PaperLib.MonoidAlgebra.sectorGrade`, `PaperLib.MonoidAlgebra.crossedEta`,
  `PaperLib.MonoidAlgebra.conjAct`, `PaperLib.CrossedGroupAlgebra.monoidAlgebra`: canonical
  untwisted crossed $G$-algebra structure on the group algebra $K[G]$ (`MonoidAlgebra K G`).

## Main results

* `PaperLib.CrossedGroupAlgebra.prod_trace_apply`,
  `PaperLib.CrossedGroupAlgebra.IsNondegenerate.prod`,
  `PaperLib.CrossedGroupAlgebra.not_isNondegenerate_prod_zero_left`: trace formula, preservation of
  nondegeneracy for $\lambda_1, \lambda_2 \in K^\times$, and degeneracy when a nontrivial factor
  has weight $0$ in `PaperLib.CrossedGroupAlgebra.prod`.
* `PaperLib.CrossedGroupAlgebra.pi_trace_apply`, `PaperLib.CrossedGroupAlgebra.IsNondegenerate.pi`:
  trace formula and preservation of nondegeneracy for $\lambda : S \to K^\times$ in
  `PaperLib.CrossedGroupAlgebra.pi`.
* `PaperLib.CrossedGroupAlgebra.iSup_monoidAlgebra_grade`,
  `PaperLib.CrossedGroupAlgebra.instIsNondegenerateMonoidAlgebra`: full sector span and
  unconditional Frobenius nondegeneracy of `PaperLib.CrossedGroupAlgebra.monoidAlgebra`.
* `PaperLib.CrossedGroupAlgebra.monoidAlgebra_perm_mul_ne_comm`,
  `PaperLib.CrossedGroupAlgebra.monoidAlgebra_perm_conjAct_ne_self`,
  `PaperLib.CrossedGroupAlgebra.exists_nontrivial_isCrossed`,
  `PaperLib.CrossedGroupAlgebra.exists_nontrivial_isNondegenerate`,
  `PaperLib.CrossedGroupAlgebra.not_isNondegenerate_prod_zero`,
  `PaperLib.CrossedGroupAlgebra.exists_nontrivial_not_isNondegenerate`: non-abelian $S_3$ and
  degenerate rescaled direct-sum witnesses.

## References

* Vladimir Turaev, *Homotopy field theory in dimension 2 and group-algebras*, 1999,
  `arXiv:math/9910010`, DOI `10.48550/arXiv.math/9910010`.
* Vladimir Turaev, *Homotopy Quantum Field Theory*, EMS Tracts in Mathematics, Vol. 10,
  European Mathematical Society, 2010, DOI `10.4171/086`.
* Joachim Kock, *Frobenius Algebras and 2D Topological Quantum Field Theories*, Cambridge
  University Press, 2003, DOI `10.1017/cbo9780511615443`.
* Gabriel Wong, *Edge modes, extended TQFT, and measurement based quantum computation*,
  arXiv:2312.00605 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace CrossedGroupAlgebra

section RescaledDirectSums

variable {G K : Type*} [Group G] [CommRing K]

/-- Turaev's binary rescaled direct sum of crossed $G$-algebras $C_1$ and $C_2$ on the product
$K$-algebra $L_1 \times L_2$ with Frobenius pairing weights $\lambda_1, \lambda_2 \in K$. -/
def prod {L₁ L₂ : Type*} [Ring L₁] [Algebra K L₁] [Ring L₂] [Algebra K L₂]
    (C₁ : CrossedGroupAlgebra G K L₁) (C₂ : CrossedGroupAlgebra G K L₂)
    (lam₁ lam₂ : K) : CrossedGroupAlgebra G K (L₁ × L₂) where
  grade α := (C₁.grade α).prod (C₂.grade α)
  eta := LinearMap.mk₂ K (fun x y ↦ lam₁ * C₁.eta x.1 y.1 + lam₂ * C₂.eta x.2 y.2)
    (fun x y z ↦ by
      simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
      ring)
    (fun r x y ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring)
    (fun x y z ↦ by
      simp only [Prod.fst_add, Prod.snd_add, map_add]
      ring)
    (fun r x y ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]
      ring)
  act :=
    { toFun := fun β ↦ (C₁.act β).prodMap (C₂.act β)
      map_one' := AlgHom.ext fun x ↦
        Prod.ext (AlgHom.congr_fun C₁.act.map_one x.1) (AlgHom.congr_fun C₂.act.map_one x.2)
      map_mul' := fun γ β ↦ AlgHom.ext fun x ↦
        Prod.ext (AlgHom.congr_fun (C₁.act.map_mul γ β) x.1)
          (AlgHom.congr_fun (C₂.act.map_mul γ β) x.2) }
  one_mem' := ⟨C₁.one_mem, C₂.one_mem⟩
  mul_mem' {α β x y} hx hy := ⟨C₁.mul_mem hx.1 hy.1, C₂.mul_mem hx.2 hy.2⟩
  eta_ortho' {α β x y} hx hy hne := by
    change lam₁ * C₁.eta x.1 y.1 + lam₂ * C₂.eta x.2 y.2 = 0
    rw [C₁.eta_ortho hx.1 hy.1 hne, C₂.eta_ortho hx.2 hy.2 hne]
    ring
  eta_symm' x y := by
    change lam₁ * C₁.eta x.1 y.1 + lam₂ * C₂.eta x.2 y.2 =
      lam₁ * C₁.eta y.1 x.1 + lam₂ * C₂.eta y.2 x.2
    rw [C₁.eta_symm, C₂.eta_symm]
  eta_mul_assoc' x y z := by
    change lam₁ * C₁.eta (x.1 * y.1) z.1 + lam₂ * C₂.eta (x.2 * y.2) z.2 =
      lam₁ * C₁.eta x.1 (y.1 * z.1) + lam₂ * C₂.eta x.2 (y.2 * z.2)
    rw [C₁.eta_mul_assoc, C₂.eta_mul_assoc]
  act_mem' α β {x} hx := ⟨C₁.act_mem α β hx.1, C₂.act_mem α β hx.2⟩
  eta_act' β x y := by
    change lam₁ * C₁.eta (C₁.act β x.1) (C₁.act β y.1) +
        lam₂ * C₂.eta (C₂.act β x.2) (C₂.act β y.2) =
      lam₁ * C₁.eta x.1 y.1 + lam₂ * C₂.eta x.2 y.2
    rw [C₁.eta_act, C₂.eta_act]
  act_self' α {x} hx := Prod.ext (C₁.act_self α hx.1) (C₂.act_self α hx.2)
  twisted_comm' α β {x y} hx hy :=
    Prod.ext (C₁.twisted_comm α β hx.1 hy.1) (C₂.twisted_comm α β hx.2 hy.2)

/-- Homogeneous degree-$\alpha$ sector of `CrossedGroupAlgebra.prod`. -/
@[simp, grind =]
lemma prod_grade {L₁ L₂ : Type*} [Ring L₁] [Algebra K L₁] [Ring L₂] [Algebra K L₂]
    (C₁ : CrossedGroupAlgebra G K L₁) (C₂ : CrossedGroupAlgebra G K L₂)
    (lam₁ lam₂ : K) (α : G) :
    (C₁.prod C₂ lam₁ lam₂).grade α = (C₁.grade α).prod (C₂.grade α) := by rfl

/-- Pointwise evaluation formula for the Frobenius form of `CrossedGroupAlgebra.prod`. -/
@[simp, grind =]
lemma prod_eta_apply {L₁ L₂ : Type*} [Ring L₁] [Algebra K L₁] [Ring L₂] [Algebra K L₂]
    (C₁ : CrossedGroupAlgebra G K L₁) (C₂ : CrossedGroupAlgebra G K L₂)
    (lam₁ lam₂ : K) (x y : L₁ × L₂) :
    (C₁.prod C₂ lam₁ lam₂).eta x y =
      lam₁ * C₁.eta x.1 y.1 + lam₂ * C₂.eta x.2 y.2 := by rfl

/-- Pointwise evaluation formula for the $G$-action of `CrossedGroupAlgebra.prod`. -/
@[simp, grind =]
lemma prod_act_apply {L₁ L₂ : Type*} [Ring L₁] [Algebra K L₁] [Ring L₂] [Algebra K L₂]
    (C₁ : CrossedGroupAlgebra G K L₁) (C₂ : CrossedGroupAlgebra G K L₂)
    (lam₁ lam₂ : K) (β : G) (x : L₁ × L₂) :
    (C₁.prod C₂ lam₁ lam₂).act β x = (C₁.act β x.1, C₂.act β x.2) := by rfl

/-- Trace formula for `CrossedGroupAlgebra.prod`:
$\varepsilon(x_1, x_2) = \lambda_1 \varepsilon_1(x_1) + \lambda_2 \varepsilon_2(x_2)$. -/
theorem prod_trace_apply {L₁ L₂ : Type*} [Ring L₁] [Algebra K L₁] [Ring L₂]
    [Algebra K L₂] (C₁ : CrossedGroupAlgebra G K L₁) (C₂ : CrossedGroupAlgebra G K L₂)
    (lam₁ lam₂ : K) (x : L₁ × L₂) :
    (C₁.prod C₂ lam₁ lam₂).trace x = lam₁ * C₁.trace x.1 + lam₂ * C₂.trace x.2 := by
  simp

/-- If $C_1$ and $C_2$ have nondegenerate Frobenius pairings and $\lambda_1, \lambda_2 \in K^\times$
are units, then `CrossedGroupAlgebra.prod` has a nondegenerate Frobenius pairing. -/
theorem IsNondegenerate.prod {L₁ L₂ : Type*} [Ring L₁] [Algebra K L₁] [Ring L₂]
    [Algebra K L₂] {C₁ : CrossedGroupAlgebra G K L₁} {C₂ : CrossedGroupAlgebra G K L₂}
    [hnd₁ : C₁.IsNondegenerate] [hnd₂ : C₂.IsNondegenerate] (lam₁ lam₂ : Kˣ) :
    (C₁.prod C₂ (lam₁ : K) (lam₂ : K)).IsNondegenerate := by
  refine isNondegenerate_of_left _ fun hx ↦ Prod.ext
    (hnd₁.eq_zero_of_eta_eq_zero_left fun y₁ ↦ ?_)
    (hnd₂.eq_zero_of_eta_eq_zero_left fun y₂ ↦ ?_)
  · exact (Units.mul_right_eq_zero lam₁).mp (by simpa using hx (y₁, 0))
  · exact (Units.mul_right_eq_zero lam₂).mp (by simpa using hx (0, y₂))

/-- If $L_1$ is nontrivial, then rescaling the left factor by $0$ in `CrossedGroupAlgebra.prod`
fails `CrossedGroupAlgebra.IsNondegenerate` regardless of the right weight $\lambda_2$. -/
theorem not_isNondegenerate_prod_zero_left {L₁ L₂ : Type*} [Ring L₁] [Algebra K L₁]
    [Nontrivial L₁] [Ring L₂] [Algebra K L₂]
    (C₁ : CrossedGroupAlgebra G K L₁) (C₂ : CrossedGroupAlgebra G K L₂) (lam₂ : K) :
    ¬ (C₁.prod C₂ 0 lam₂).IsNondegenerate := fun hnd ↦
  one_ne_zero (congr_arg Prod.fst <|
    hnd.eq_zero_of_eta_eq_zero_left (x := ((1 : L₁), (0 : L₂))) fun y ↦ by simp)

/-- Coordinatewise $G$-action by $K$-algebra endomorphisms on $\prod_{s \in S} L^{(s)}$. -/
def piAct {S : Type*} {L : S → Type*} [∀ s, Ring (L s)] [∀ s, Algebra K (L s)]
    (C : ∀ s : S, CrossedGroupAlgebra G K (L s)) :
    G →* ((∀ s : S, L s) →ₐ[K] (∀ s : S, L s)) where
  toFun β := AlgHom.pi fun s ↦ ((C s).act β).comp (Pi.evalAlgHom K _ s)
  map_one' := AlgHom.ext fun x ↦ funext fun s ↦ by simp
  map_mul' γ β := AlgHom.ext fun x ↦ funext fun s ↦
    AlgHom.congr_fun ((C s).act.map_mul γ β) (x s)

/-- Coordinatewise evaluation formula for `CrossedGroupAlgebra.piAct`. -/
@[simp, grind =]
lemma piAct_apply {S : Type*} {L : S → Type*} [∀ s, Ring (L s)] [∀ s, Algebra K (L s)]
    (C : ∀ s : S, CrossedGroupAlgebra G K (L s)) (β : G) (x : ∀ s : S, L s) (s : S) :
    piAct C β x s = (C s).act β (x s) := by rfl

/-- Defining formula for `CrossedGroupAlgebra.piAct`. -/
lemma piAct_def {S : Type*} {L : S → Type*} [∀ s, Ring (L s)] [∀ s, Algebra K (L s)]
    (C : ∀ s : S, CrossedGroupAlgebra G K (L s)) (β : G) :
    (piAct C β : (∀ s : S, L s) → ∀ s : S, L s) = fun x s ↦ (C s).act β (x s) := by rfl

/-- Turaev's finite $S$-indexed rescaled direct sum of crossed $G$-algebras $\{C_s\}_{s \in S}$ on
the product $K$-algebra $\prod_{s \in S} L^{(s)}$ with pairing weights $\lambda : S \to K$. -/
def pi {S : Type*} [Fintype S] {L : S → Type*} [∀ s, Ring (L s)] [∀ s, Algebra K (L s)]
    (C : ∀ s : S, CrossedGroupAlgebra G K (L s)) (lam : S → K) :
    CrossedGroupAlgebra G K (∀ s : S, L s) where
  grade α := Submodule.pi Set.univ fun s ↦ (C s).grade α
  eta := LinearMap.mk₂ K (fun x y ↦ ∑ s : S, lam s * (C s).eta (x s) (y s))
    (fun x y z ↦ by simp [map_add, mul_add, Finset.sum_add_distrib])
    (fun r x y ↦ by
      simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by ring)
    (fun x y z ↦ by simp [map_add, mul_add, Finset.sum_add_distrib])
    (fun r x y ↦ by
      simp only [Pi.smul_apply, map_smul, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by ring)
  act := piAct C
  one_mem' s _ := (C s).one_mem
  mul_mem' {α β x y} hx hy s _ := (C s).mul_mem (hx s trivial) (hy s trivial)
  eta_ortho' {α β x y} hx hy hne := Finset.sum_eq_zero fun s _ ↦ by
    rw [(C s).eta_ortho (hx s trivial) (hy s trivial) hne, mul_zero]
  eta_symm' x y := Finset.sum_congr rfl fun s _ ↦ by rw [(C s).eta_symm]
  eta_mul_assoc' x y z := Finset.sum_congr rfl fun s _ ↦ by
    simp only [Pi.mul_apply, (C s).eta_mul_assoc]
  act_mem' α β {x} hx s _ := (C s).act_mem α β (hx s trivial)
  eta_act' β x y := Finset.sum_congr rfl fun s _ ↦ by
    simp only [piAct_apply, (C s).eta_act]
  act_self' α {x} hx := funext fun s ↦ (C s).act_self α (hx s trivial)
  twisted_comm' α β {x y} hx hy :=
    funext fun s ↦ (C s).twisted_comm α β (hx s trivial) (hy s trivial)

/-- Membership characterization for the homogeneous sectors of `CrossedGroupAlgebra.pi`. -/
@[grind =]
lemma mem_pi_grade_iff {S : Type*} [Fintype S] {L : S → Type*} [∀ s, Ring (L s)]
    [∀ s, Algebra K (L s)] (C : ∀ s : S, CrossedGroupAlgebra G K (L s)) (lam : S → K)
    (α : G) (x : ∀ s : S, L s) :
    x ∈ (pi C lam).grade α ↔ ∀ s : S, x s ∈ (C s).grade α := by
  rw [show (pi C lam).grade α = Submodule.pi Set.univ fun s ↦ (C s).grade α from rfl]
  simp

/-- Pointwise evaluation formula for the Frobenius form of `CrossedGroupAlgebra.pi`. -/
@[simp, grind =]
lemma pi_eta_apply {S : Type*} [Fintype S] {L : S → Type*} [∀ s, Ring (L s)]
    [∀ s, Algebra K (L s)] (C : ∀ s : S, CrossedGroupAlgebra G K (L s)) (lam : S → K)
    (x y : ∀ s : S, L s) :
    (pi C lam).eta x y = ∑ s : S, lam s * (C s).eta (x s) (y s) := by rfl

/-- Coordinatewise evaluation formula for the $G$-action of `CrossedGroupAlgebra.pi`. -/
@[simp, grind =]
lemma pi_act_apply {S : Type*} [Fintype S] {L : S → Type*} [∀ s, Ring (L s)]
    [∀ s, Algebra K (L s)] (C : ∀ s : S, CrossedGroupAlgebra G K (L s)) (lam : S → K)
    (β : G) (x : ∀ s : S, L s) (s : S) :
    (pi C lam).act β x s = (C s).act β (x s) := by rfl

/-- Trace formula for `CrossedGroupAlgebra.pi`:
$\varepsilon(x) = \sum_{s \in S} \lambda_s \varepsilon^{(s)}(x_s)$. -/
theorem pi_trace_apply {S : Type*} [Fintype S] {L : S → Type*} [∀ s, Ring (L s)]
    [∀ s, Algebra K (L s)] (C : ∀ s : S, CrossedGroupAlgebra G K (L s)) (lam : S → K)
    (x : ∀ s : S, L s) :
    (pi C lam).trace x = ∑ s : S, lam s * (C s).trace (x s) := by
  simp

/-- If every factor $C_s$ ($s \in S$) has a nondegenerate Frobenius pairing and every rescaling
weight $\lambda_s \in K^\times$ is a unit, then `CrossedGroupAlgebra.pi` has a nondegenerate
Frobenius pairing. -/
theorem IsNondegenerate.pi {S : Type*} [Fintype S] {L : S → Type*} [∀ s, Ring (L s)]
    [∀ s, Algebra K (L s)] {C : ∀ s : S, CrossedGroupAlgebra G K (L s)}
    [hnd : ∀ s : S, (C s).IsNondegenerate] (lam : S → Kˣ) :
    (CrossedGroupAlgebra.pi C (fun s ↦ (lam s : K))).IsNondegenerate := by
  classical
  refine isNondegenerate_of_left _ fun hx ↦ funext fun s ↦
    (hnd s).eq_zero_of_eta_eq_zero_left fun y_s ↦ ?_
  have h0 := hx (Pi.single s y_s)
  rw [pi_eta_apply, Finset.sum_eq_single s] at h0
  · exact (Units.mul_right_eq_zero (lam s)).mp (by simpa using h0)
  · intro t _ hts
    simp [Pi.single_eq_of_ne hts]
  · simp

end RescaledDirectSums

end CrossedGroupAlgebra

namespace MonoidAlgebra

open _root_.MonoidAlgebra

/-- Homogeneous degree-$\alpha$ sector submodule $K e_\alpha \le K[G]$ of `MonoidAlgebra`. -/
noncomputable def sectorGrade (G K : Type*) [Semiring K] (α : G) :
    Submodule K (_root_.MonoidAlgebra K G) :=
  LinearMap.range (lsingle α : K →ₗ[K] _root_.MonoidAlgebra K G)

/-- Membership characterization for `MonoidAlgebra.sectorGrade`. -/
@[grind =]
lemma mem_sectorGrade_iff {G K : Type*} [Semiring K] (α : G) (x : _root_.MonoidAlgebra K G) :
    x ∈ sectorGrade G K α ↔ ∃ c : K, single α c = x := by
  rw [show sectorGrade G K α = LinearMap.range (lsingle α : K →ₗ[K] _root_.MonoidAlgebra K G)
    from rfl]
  exact LinearMap.mem_range

/-- Defining formula for `MonoidAlgebra.sectorGrade`. -/
lemma sectorGrade_def (G K : Type*) [Semiring K] (α : G) :
    sectorGrade G K α = LinearMap.range (lsingle α : K →ₗ[K] _root_.MonoidAlgebra K G) := by
  rfl

/-- Neutral-coefficient Frobenius $K$-bilinear form $\eta(x, y) = (x y)_1$ on `MonoidAlgebra`
($K[G]$). -/
noncomputable def crossedEta (G K : Type*) [Monoid G] [CommSemiring K] :
    _root_.MonoidAlgebra K G →ₗ[K] _root_.MonoidAlgebra K G →ₗ[K] K :=
  LinearMap.mk₂ K (fun x y ↦ (x * y).coeff 1)
    (fun x y z ↦ by simp [add_mul]) (fun r x y ↦ by simp)
    (fun x y z ↦ by simp [mul_add]) (fun r x y ↦ by simp)

/-- Pointwise evaluation formula for `MonoidAlgebra.crossedEta`. -/
@[simp, grind =]
lemma crossedEta_apply {G K : Type*} [Monoid G] [CommSemiring K]
    (x y : _root_.MonoidAlgebra K G) :
    crossedEta G K x y = (x * y).coeff 1 := by
  rfl

/-- Defining formula for `MonoidAlgebra.crossedEta`. -/
lemma crossedEta_def (G K : Type*) [Monoid G] [CommSemiring K] :
    crossedEta G K =
      LinearMap.mk₂ K (fun x y ↦ (x * y).coeff 1)
        (fun x y z ↦ by simp [add_mul]) (fun r x y ↦ by simp)
        (fun x y z ↦ by simp [mul_add]) (fun r x y ↦ by simp) := by
  rfl

/-- Evaluation of `MonoidAlgebra.crossedEta` on basis monomials:
$\eta(a e_\alpha, b e_\beta) = a b$ if $\alpha\beta = 1$, and $0$ otherwise. -/
lemma crossedEta_single {G K : Type*} [Monoid G] [DecidableEq G] [CommSemiring K]
    (α β : G) (a b : K) :
    crossedEta G K (single α a) (single β b) = if α * β = 1 then a * b else 0 := by
  simp [coeff_single, Finsupp.single_apply, eq_comm]

/-- Conjugation $K$-algebra endomorphism action
$\varphi : G \to \mathrm{End}_{K\text{-}\mathrm{alg}}(K[G])$ sending $e_\alpha \mapsto
e_{\beta\alpha\beta^{-1}}$ on `MonoidAlgebra`. -/
noncomputable def conjAct (G K : Type*) [Group G] [CommSemiring K] :
    G →* (_root_.MonoidAlgebra K G →ₐ[K] _root_.MonoidAlgebra K G) where
  toFun β := mapDomainAlgHom K K (MulAut.conj β : G →* G)
  map_one' := by ext; simp
  map_mul' γ β := by ext; simp [mul_assoc]

/-- Action of `MonoidAlgebra.conjAct` on basis monomials $a e_\alpha$. -/
@[simp, grind =]
lemma conjAct_single {G K : Type*} [Group G] [CommSemiring K] (β α : G) (a : K) :
    conjAct G K β (single α a) = single (β * α * β⁻¹) a := by
  simp [conjAct]

/-- Defining formula for `MonoidAlgebra.conjAct`. -/
lemma conjAct_def (G K : Type*) [Group G] [CommSemiring K] :
    (conjAct G K : G → _root_.MonoidAlgebra K G →ₐ[K] _root_.MonoidAlgebra K G) =
      fun β ↦ mapDomainAlgHom K K (MulAut.conj β : G →* G) := by
  rfl

/-- Multiplicative $G$-grading instance on `MonoidAlgebra.sectorGrade`. -/
instance instIsMulGradedSubmoduleSectorGrade (G K : Type*) [Monoid G] [Semiring K] :
    CrossedGroupAlgebra.IsMulGradedSubmodule (sectorGrade G K) where
  one_mem := ⟨1, one_def.symm⟩
  mul_mem {α β x y} hx hy := by
    rw [mem_sectorGrade_iff] at hx hy ⊢
    rcases hx with ⟨a, rfl⟩
    rcases hy with ⟨b, rfl⟩
    exact ⟨a * b, (single_mul_single _ _ _ _).symm⟩

/-- Crossed Frobenius bilinear form instance on `MonoidAlgebra.sectorGrade` and
`MonoidAlgebra.crossedEta`. -/
instance instIsCrossedFrobeniusFormSectorGradeCrossedEta (G K : Type*) [Group G] [CommSemiring K] :
    CrossedGroupAlgebra.IsCrossedFrobeniusForm (sectorGrade G K) (crossedEta G K) where
  eta_ortho {α β x y} hx hy hne := by
    classical
    rw [mem_sectorGrade_iff] at hx hy
    rcases hx with ⟨a, rfl⟩
    rcases hy with ⟨b, rfl⟩
    simp [coeff_single, hne]
  eta_symm := coeff_one_mul_comm
  eta_mul_assoc x y z := by simp [mul_assoc]

/-- Conjugation-graded $G$-action instance on `MonoidAlgebra.sectorGrade` and
`MonoidAlgebra.conjAct`. -/
instance instIsConjGradedActionSectorGradeConjAct (G K : Type*) [Group G] [CommSemiring K] :
    CrossedGroupAlgebra.IsConjGradedAction (sectorGrade G K) (conjAct G K) where
  act_mem α β {x} hx := by
    rw [mem_sectorGrade_iff] at hx ⊢
    rcases hx with ⟨a, rfl⟩
    exact ⟨a, (conjAct_single β α a).symm⟩

/-- Action-invariant bilinear form instance on `MonoidAlgebra.crossedEta` and
`MonoidAlgebra.conjAct`. -/
instance instIsActionInvariantFormCrossedEtaConjAct (G K : Type*) [Group G] [CommSemiring K] :
    CrossedGroupAlgebra.IsActionInvariantForm (crossedEta G K) (conjAct G K) where
  eta_act β x y := by
    rw [crossedEta_apply, ← map_mul, crossedEta_apply]
    simpa [conjAct, ← domCongr_toAlgHom] using
      coeff_domCongr (R := K) (A := K) (MulAut.conj β) (x * y) 1

/-- Self-action triviality and twisted commutativity instance on `MonoidAlgebra.sectorGrade` and
`MonoidAlgebra.conjAct`. -/
instance instIsTwistedCommutativeSectorGradeConjAct (G K : Type*) [Group G] [CommSemiring K] :
    CrossedGroupAlgebra.IsTwistedCommutative (sectorGrade G K) (conjAct G K) where
  act_self α {x} hx := by
    rw [mem_sectorGrade_iff] at hx
    rcases hx with ⟨a, rfl⟩
    simp
  twisted_comm α β {x y} hx hy := by
    rw [mem_sectorGrade_iff] at hx hy
    rcases hx with ⟨a, rfl⟩
    rcases hy with ⟨b, rfl⟩
    simp [mul_comm a b]

/-- Combined `CrossedGroupAlgebra.IsCrossed` mixin instance on `MonoidAlgebra`. -/
instance instIsCrossed (G K : Type*) [Group G] [CommSemiring K] :
    CrossedGroupAlgebra.IsCrossed (sectorGrade G K) (crossedEta G K) (conjAct G K) where

end MonoidAlgebra

namespace CrossedGroupAlgebra

/-- Turaev's canonical untwisted crossed $G$-algebra structure on the group algebra `MonoidAlgebra`
($K[G]$) over any group $G$ and commutative ring $K$. -/
noncomputable def monoidAlgebra (G K : Type*) [Group G] [CommRing K] :
    CrossedGroupAlgebra G K (_root_.MonoidAlgebra K G) :=
  mkOfClass (MonoidAlgebra.sectorGrade G K) (MonoidAlgebra.crossedEta G K)
    (MonoidAlgebra.conjAct G K)

/-- The `grade` field of `CrossedGroupAlgebra.monoidAlgebra` is `MonoidAlgebra.sectorGrade`. -/
@[simp, grind =]
lemma monoidAlgebra_grade (G K : Type*) [Group G] [CommRing K] :
    (monoidAlgebra G K).grade = MonoidAlgebra.sectorGrade G K := by rfl

/-- The `eta` field of `CrossedGroupAlgebra.monoidAlgebra` is `MonoidAlgebra.crossedEta`. -/
@[simp, grind =]
lemma monoidAlgebra_eta (G K : Type*) [Group G] [CommRing K] :
    (monoidAlgebra G K).eta = MonoidAlgebra.crossedEta G K := by rfl

/-- The `act` field of `CrossedGroupAlgebra.monoidAlgebra` is `MonoidAlgebra.conjAct`. -/
@[simp, grind =]
lemma monoidAlgebra_act (G K : Type*) [Group G] [CommRing K] :
    (monoidAlgebra G K).act = MonoidAlgebra.conjAct G K := by rfl

/-- Defining formula for `CrossedGroupAlgebra.monoidAlgebra`. -/
lemma monoidAlgebra_def (G K : Type*) [Group G] [CommRing K] :
    monoidAlgebra G K =
      mkOfClass (MonoidAlgebra.sectorGrade G K) (MonoidAlgebra.crossedEta G K)
        (MonoidAlgebra.conjAct G K) := by rfl

/-- The Frobenius trace of `CrossedGroupAlgebra.monoidAlgebra` extracts the identity coefficient
$\varepsilon(x) = x_1$. -/
theorem monoidAlgebra_trace_apply (G K : Type*) [Group G] [CommRing K]
    (x : _root_.MonoidAlgebra K G) :
    (monoidAlgebra G K).trace x = x.coeff 1 := by
  simp

/-- The homogeneous sectors $\{K e_\alpha\}_{\alpha \in G}$ span `MonoidAlgebra` ($K[G]$). -/
theorem iSup_monoidAlgebra_grade (G K : Type*) [Group G] [CommRing K] :
    ⨆ α : G, (monoidAlgebra G K).grade α = ⊤ := by
  ext x
  simp only [Submodule.mem_top, iff_true]
  induction x using _root_.MonoidAlgebra.induction_linear with
  | zero => exact zero_mem _
  | add _ _ hx hy => exact add_mem hx hy
  | single α a =>
    exact Submodule.mem_iSup_of_mem α ((MonoidAlgebra.mem_sectorGrade_iff α _).mpr ⟨a, rfl⟩)

/-- The Frobenius pairing on `CrossedGroupAlgebra.monoidAlgebra` ($K[G]$) is nondegenerate over
every group $G$ and commutative ring $K$. -/
instance instIsNondegenerateMonoidAlgebra (G K : Type*) [Group G] [CommRing K] :
    (monoidAlgebra G K).IsNondegenerate :=
  isNondegenerate_of_left _ fun {x} hx ↦ _root_.MonoidAlgebra.ext (Finsupp.ext fun α ↦ by
    simpa using hx (_root_.MonoidAlgebra.single α⁻¹ 1))

/-- Non-abelian multiplication witness on $S_3$: in $K[S_3]$ over any nontrivial commutative ring
$K$, the transpositions $(0\,1)$ and $(1\,2)$ satisfy $e_{(0\,1)} e_{(1\,2)} \ne
e_{(1\,2)} e_{(0\,1)}$. -/
theorem monoidAlgebra_perm_mul_ne_comm (K : Type*) [CommRing K] [Nontrivial K] :
    (_root_.MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) (1 : K)) *
        _root_.MonoidAlgebra.single (Equiv.swap (1 : Fin 3) 2) (1 : K) ≠
      (_root_.MonoidAlgebra.single (Equiv.swap (1 : Fin 3) 2) (1 : K)) *
        _root_.MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) (1 : K) := by
  simp only [_root_.MonoidAlgebra.single_mul_single, one_mul, ne_eq,
    _root_.MonoidAlgebra.single_left_inj (one_ne_zero : (1 : K) ≠ 0)]
  decide

/-- Non-abelian crossed-action witness on $S_3$: in $K[S_3]$ over any nontrivial commutative ring
$K$, conjugation by $(1\,2)$ moves $e_{(0\,1)}$ to a distinct sector ($\varphi_{(1\,2)}(e_{(0\,1)})
\ne e_{(0\,1)}$). -/
theorem monoidAlgebra_perm_conjAct_ne_self (K : Type*) [CommRing K] [Nontrivial K] :
    (monoidAlgebra (Equiv.Perm (Fin 3)) K).act (Equiv.swap (1 : Fin 3) 2)
        (_root_.MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) (1 : K)) ≠
      _root_.MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) (1 : K) := by
  simp only [monoidAlgebra_act, MonoidAlgebra.conjAct_single, ne_eq,
    _root_.MonoidAlgebra.single_left_inj (one_ne_zero : (1 : K) ≠ 0)]
  decide

/-- Joint positive non-vacuity witness for `CrossedGroupAlgebra.IsCrossed` on the non-abelian group
algebra $K[S_3]$ over any nontrivial commutative ring $K$, exhibiting non-commutative multiplication
and nontrivial crossed conjugation action. -/
theorem exists_nontrivial_isCrossed (K : Type*) [CommRing K] [Nontrivial K] :
    ∃ (grade : Equiv.Perm (Fin 3) → Submodule K (_root_.MonoidAlgebra K (Equiv.Perm (Fin 3))))
      (eta : _root_.MonoidAlgebra K (Equiv.Perm (Fin 3)) →ₗ[K]
        _root_.MonoidAlgebra K (Equiv.Perm (Fin 3)) →ₗ[K] K)
      (act : Equiv.Perm (Fin 3) →*
        (_root_.MonoidAlgebra K (Equiv.Perm (Fin 3)) →ₐ[K]
          _root_.MonoidAlgebra K (Equiv.Perm (Fin 3))))
      (x y : _root_.MonoidAlgebra K (Equiv.Perm (Fin 3))) (β : Equiv.Perm (Fin 3)),
      IsCrossed grade eta act ∧ x * y ≠ y * x ∧ act β x ≠ x :=
  ⟨MonoidAlgebra.sectorGrade (Equiv.Perm (Fin 3)) K,
    MonoidAlgebra.crossedEta (Equiv.Perm (Fin 3)) K,
    MonoidAlgebra.conjAct (Equiv.Perm (Fin 3)) K,
    _root_.MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) (1 : K),
    _root_.MonoidAlgebra.single (Equiv.swap (1 : Fin 3) 2) (1 : K),
    Equiv.swap (1 : Fin 3) 2,
    inferInstance,
    monoidAlgebra_perm_mul_ne_comm K,
    monoidAlgebra_perm_conjAct_ne_self K⟩

/-- Positive non-vacuity witness for `CrossedGroupAlgebra.IsNondegenerate` on the nontrivial
group-algebra carrier $K[G]$. -/
theorem exists_nontrivial_isNondegenerate (G K : Type*) [Group G] [CommRing K] [Nontrivial K] :
    ∃ C : CrossedGroupAlgebra G K (_root_.MonoidAlgebra K G),
      Nontrivial (_root_.MonoidAlgebra K G) ∧ C.IsNondegenerate :=
  ⟨monoidAlgebra G K, inferInstance, inferInstance⟩

/-- Over any nontrivial commutative ring $K$, the $(0, 0)$-rescaled direct sum of two copies of
`CrossedGroupAlgebra.monoidAlgebra` is a crossed $G$-algebra whose Frobenius pairing fails
`CrossedGroupAlgebra.IsNondegenerate`. -/
theorem not_isNondegenerate_prod_zero (G K : Type*) [Group G] [CommRing K] [Nontrivial K] :
    ¬ ((monoidAlgebra G K).prod (monoidAlgebra G K) 0 0).IsNondegenerate :=
  not_isNondegenerate_prod_zero_left (monoidAlgebra G K) (monoidAlgebra G K) 0

/-- Non-tautology witness for `CrossedGroupAlgebra.IsNondegenerate` on a nontrivial crossed
$G$-algebra over a nontrivial commutative ring $K$. -/
theorem exists_nontrivial_not_isNondegenerate (G K : Type*) [Group G] [CommRing K] [Nontrivial K] :
    ∃ C : CrossedGroupAlgebra G K (_root_.MonoidAlgebra K G × _root_.MonoidAlgebra K G),
      ¬ C.IsNondegenerate :=
  ⟨(monoidAlgebra G K).prod (monoidAlgebra G K) 0 0, not_isNondegenerate_prod_zero G K⟩

end CrossedGroupAlgebra

end PaperLib

end
