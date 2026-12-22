module

public import PaperLib.InformationTheory.Coding.CoveringRate
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import TauCeti.InformationTheory.Coding.Binary.TypeII
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.TotallyIsotropic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Mathlib.LinearAlgebra.QuadraticForm.Radical
import Mathlib.Tactic.FinCases
import TauCeti.InformationTheory.Coding.Binary.Generators
import TauCeti.InformationTheory.Coding.DirectSum
import TauCeti.InformationTheory.Coding.Elementary.Basic
import TauCeti.InformationTheory.Coding.EuclideanDual
import TauCeti.InformationTheory.Coding.Reindex

/-!
# MacWilliams–Sloane–Thompson Type II Binary Gilbert–Varshamov Bound

This module proves unconditionally under standard Lean axioms that asymptotically good Type II
(self-dual, doubly-even) binary linear codes exist at rate $1/2$ and relative minimum distance at
least $1/16$ (MacWilliams–Sloane–Thompson, 1972):

1. **Hyperbolic quadratic spaces over $\mathbb{F}_2$**: `InformationTheory.stdHyperbolicForm`
   equips $(\mathbb{F}_2^r) \times (\mathbb{F}_2^r)$ with the standard hyperbolic quadratic form
   $(u, v) \mapsto u \cdot v$. Every finite-dimensional quadratic space $(V, Q)$ over $\mathbb{F}_2$
   with nondegenerate polar form and a totally isotropic subspace $L$ of half the ambient dimension
   is isometrically equivalent to `stdHyperbolicForm (finrank L)`
   (`InformationTheory.equivalent_stdHyperbolicForm_of_isTotallyIsotropic`).
2. **Hyperbolic avoidance by double counting**: in any $2r$-dimensional hyperbolic quadratic space
   $(V, Q)$ over $\mathbb{F}_2$ ($r \ge 1$), any set $S$ of nonzero vectors with
   $\lvert S \rvert < 2^{r - 1} + 1$ is disjoint from at least one $r$-dimensional totally isotropic
   subspace (`InformationTheory.exists_isTotallyIsotropic_disjoint_of_card_lt`).
3. **Type II Gilbert–Varshamov existence bound**: for every $m \ge 3$ (block length $n = 8m$),
   applying the avoidance theorem to the half-weight quadratic form on the even-weight code
   modulo the all-ones word and estimating $H_2(1/16) \le 3/8$ produces a Type II binary linear
   code $C \le \mathbb{F}_2^{8m}$ of dimension $4m$ and minimum Hamming distance at least
   $\lceil 8m / 16 \rceil \ge 8m / 16$ (`InformationTheory.exists_typeII_code_sixteenth`,
   `InformationTheory.exists_typeII_code_family_sixteenth`).
4. **Concrete $n = 8$ witness and $n = 4$ sharpness**:
   `InformationTheory.typeII_gilbert_varshamov_witness_eight` verifies the $[8, 4, 4]$ extended
   binary Hamming code in $\mathbb{F}_2^8$, and `InformationTheory.not_exists_typeII_code_four`
   shows no Type II code exists at length $4$.

## Main declarations

* `InformationTheory.stdHyperbolicForm`, `InformationTheory.stdHyperbolicForm_def`,
  `InformationTheory.stdHyperbolicForm_apply`, `InformationTheory.polar_stdHyperbolicForm`,
  `InformationTheory.nondegenerate_polarBilin_stdHyperbolicForm`
* `InformationTheory.equivalent_stdHyperbolicForm_of_isTotallyIsotropic`
* `InformationTheory.exists_isTotallyIsotropic_disjoint_of_card_lt`
* `InformationTheory.exists_typeII_code_sixteenth`
* `InformationTheory.exists_typeII_code_family_sixteenth`
* `InformationTheory.typeII_gilbert_varshamov_witness_eight`
* `InformationTheory.not_exists_typeII_code_four`

## References

* K. Sai Mineesh Reddy, Navin Kashyap, *Asymptotically good CSS codes that realize the logical
  transversal Clifford group fault-tolerantly*, arXiv:2601.08568 (2026) (source licensed under
  CC BY 4.0).
-/

public section

open Finset Matrix Module QuadraticMap TauCeti

namespace InformationTheory

/-! ### Standard hyperbolic quadratic spaces over $\mathbb{F}_2$ -/

section HyperbolicZModTwo

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

private lemma zmod2_ne_zero_iff (a : ZMod 2) : a ≠ 0 ↔ a = 1 := by
  revert a; decide

private lemma polar_self_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (Q : QuadraticForm (ZMod 2) V) (x : V) :
    QuadraticMap.polar Q x x = 0 := by
  rw [QuadraticMap.polar_self, two_smul]
  exact zmod2_add_self (Q x)

private lemma polarBilin_isRefl_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (Q : QuadraticForm (ZMod 2) V) :
    Q.polarBilin.IsRefl :=
  LinearMap.BilinForm.IsAlt.isRefl fun x ↦ by
    rw [QuadraticMap.polarBilin_apply_apply]
    exact polar_self_zmod2 Q x

private lemma polarBilin_nondegenerate_iff_zmod2 {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] (Q : QuadraticForm (ZMod 2) V) :
    Q.polarBilin.Nondegenerate ↔ ∀ x : V, (∀ y : V, QuadraticMap.polar Q x y = 0) → x = 0 :=
  ⟨fun h x hx ↦ h.1 x fun y ↦ by simpa using hx y,
    fun h ↦ ⟨h, fun y hy ↦ h y fun x ↦ by simpa [QuadraticMap.polar_comm] using hy x⟩⟩

/-- Standard hyperbolic quadratic form $Q_r(u, v) = u \cdot v$ on $\mathbb{F}_2^r \times
\mathbb{F}_2^r$. -/
def stdHyperbolicForm (r : ℕ) :
    QuadraticForm (ZMod 2) ((Fin r → ZMod 2) × (Fin r → ZMod 2)) where
  toFun p := p.1 ⬝ᵥ p.2
  toFun_smul a p := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  exists_companion' :=
    ⟨LinearMap.mk₂ (ZMod 2)
      (fun p q ↦ p.1 ⬝ᵥ q.2 + p.2 ⬝ᵥ q.1)
      (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, add_dotProduct]; ring)
      (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, dotProduct_add]; ring)
      (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring),
    fun p q ↦ by
      simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, LinearMap.mk₂_apply]
      rw [dotProduct_comm q.1 p.2]
      ring⟩

/-- Definitional evaluation of `InformationTheory.stdHyperbolicForm`. -/
theorem stdHyperbolicForm_def (r : ℕ) :
    ⇑(stdHyperbolicForm r) = fun p : (Fin r → ZMod 2) × (Fin r → ZMod 2) ↦ p.1 ⬝ᵥ p.2 := by
  rfl

/-- Evaluation formula for `InformationTheory.stdHyperbolicForm`. -/
@[simp, grind =]
theorem stdHyperbolicForm_apply (r : ℕ) (p : (Fin r → ZMod 2) × (Fin r → ZMod 2)) :
    stdHyperbolicForm r p = p.1 ⬝ᵥ p.2 := by
  rfl

/-- Polar bilinear pairing of `InformationTheory.stdHyperbolicForm`. -/
@[simp, grind =]
theorem polar_stdHyperbolicForm (r : ℕ) (p q : (Fin r → ZMod 2) × (Fin r → ZMod 2)) :
    QuadraticMap.polar (stdHyperbolicForm r) p q = p.1 ⬝ᵥ q.2 + p.2 ⬝ᵥ q.1 := by
  simp only [QuadraticMap.polar, stdHyperbolicForm_apply, Prod.fst_add, Prod.snd_add,
    add_dotProduct, dotProduct_add]
  rw [dotProduct_comm q.1 p.2]
  ring

/-- The polar bilinear form of `InformationTheory.stdHyperbolicForm` is nondegenerate. -/
theorem nondegenerate_polarBilin_stdHyperbolicForm (r : ℕ) :
    (stdHyperbolicForm r).polarBilin.Nondegenerate := by
  rw [polarBilin_nondegenerate_iff_zmod2]
  intro p hp
  ext i
  · simpa [polar_stdHyperbolicForm] using hp (0, Pi.single i 1)
  · simpa [polar_stdHyperbolicForm] using hp (Pi.single i 1, 0)

private def stdHyperbolicLeft (r : ℕ) :
    Submodule (ZMod 2) ((Fin r → ZMod 2) × (Fin r → ZMod 2)) :=
  LinearMap.range (LinearMap.inl (ZMod 2) (Fin r → ZMod 2) (Fin r → ZMod 2))

private lemma stdHyperbolicLeft_isTotallyIsotropic (r : ℕ) :
    (stdHyperbolicForm r).IsTotallyIsotropic (stdHyperbolicLeft r) := by
  rw [QuadraticMap.isTotallyIsotropic_iff]
  rintro _ ⟨u, rfl⟩
  simp

private lemma finrank_stdHyperbolicLeft (r : ℕ) :
    Module.finrank (ZMod 2) (stdHyperbolicLeft r) = r := by
  rw [stdHyperbolicLeft, LinearMap.finrank_range_of_inj LinearMap.inl_injective,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

private lemma finrank_stdHyperbolicSpace (r : ℕ) :
    Module.finrank (ZMod 2) ((Fin r → ZMod 2) × (Fin r → ZMod 2)) = 2 * r := by
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, two_mul]

/-! ### Hyperbolic classification over $\mathbb{F}_2$ -/

private noncomputable def isometryEquivStdHyperbolicSucc (r : ℕ) :
    (stdHyperbolicForm (r + 1)).IsometryEquiv
      ((stdHyperbolicForm 1).prod (stdHyperbolicForm r)) where
  toFun p := ((fun _ ↦ p.1 0, fun _ ↦ p.2 0), (Fin.tail p.1, Fin.tail p.2))
  invFun q := (Fin.cons (q.1.1 0) q.2.1, Fin.cons (q.1.2 0) q.2.2)
  left_inv p := by ext i <;> simp [Fin.cons_self_tail]
  right_inv q := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> ext i
    · simp [Fin.fin_one_eq_zero i]
    · simp [Fin.fin_one_eq_zero i]
    · simp
    · simp
  map_add' p q := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> ext i <;> rfl
  map_smul' a p := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> ext i <;> rfl
  map_app' p := by
    simp [QuadraticMap.prod_apply, dotProduct, Fin.sum_univ_succ, Fin.tail]

private def hyperbolicPlaneMap {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (e f : V) :
    ((Fin 1 → ZMod 2) × (Fin 1 → ZMod 2)) →ₗ[ZMod 2] V where
  toFun p := p.1 0 • e + p.2 0 • f
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; module
  map_smul' a p := by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
    RingHom.id_apply]; module

private lemma hyperbolicPlaneMap_injective {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {Q : QuadraticForm (ZMod 2) V} {e f : V} (hef : QuadraticMap.polar Q e f = 1) :
    Function.Injective (hyperbolicPlaneMap e f) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have hpe : QuadraticMap.polar Q e (p.1 0 • e + p.2 0 • f) = 0 := by
    change QuadraticMap.polar Q e (hyperbolicPlaneMap e f p) = 0
    rw [hp, QuadraticMap.polar_zero_right]
  have hpf : QuadraticMap.polar Q f (p.1 0 • e + p.2 0 • f) = 0 := by
    change QuadraticMap.polar Q f (hyperbolicPlaneMap e f p) = 0
    rw [hp, QuadraticMap.polar_zero_right]
  rw [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
    QuadraticMap.polar_smul_right, polar_self_zmod2, smul_zero, zero_add, hef, smul_eq_mul,
    mul_one] at hpe
  rw [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
    QuadraticMap.polar_smul_right, polar_self_zmod2, smul_zero, add_zero,
    QuadraticMap.polar_comm Q f e, hef, smul_eq_mul, mul_one] at hpf
  ext i <;> simp [Fin.fin_one_eq_zero i, hpf, hpe]

private lemma range_hyperbolicPlaneMap {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (e f : V) :
    LinearMap.range (hyperbolicPlaneMap e f) = Submodule.span (ZMod 2) {e, f} := by
  apply le_antisymm
  · rintro _ ⟨p, rfl⟩
    exact Submodule.mem_span_pair.mpr ⟨p.1 0, p.2 0, rfl⟩
  · rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨⟨(fun _ ↦ 1, 0), ?_⟩, ⟨(0, fun _ ↦ 1), ?_⟩⟩ <;> simp [hyperbolicPlaneMap]

private lemma isCompl_span_pair_orthogonal {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {Q : QuadraticForm (ZMod 2) V} {e f : V} (hef : QuadraticMap.polar Q e f = 1) :
    IsCompl (Submodule.span (ZMod 2) {e, f})
      (LinearMap.BilinForm.orthogonal Q.polarBilin (Submodule.span (ZMod 2) {e, f})) := by
  set H := Submodule.span (ZMod 2) {e, f}
  set V' := LinearMap.BilinForm.orthogonal Q.polarBilin H
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    rintro x ⟨hxH, hxV'⟩
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hxH
    have hxe : Q.polarBilin e (a • e + b • f) = 0 :=
      (LinearMap.BilinForm.mem_orthogonal_iff.mp hxV') e
        (Submodule.subset_span (Set.mem_insert e _))
    have hxf : Q.polarBilin f (a • e + b • f) = 0 :=
      (LinearMap.BilinForm.mem_orthogonal_iff.mp hxV') f
        (Submodule.subset_span (Set.mem_insert_of_mem e (Set.mem_singleton f)))
    simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_add_right,
      QuadraticMap.polar_smul_right, polar_self_zmod2, hef, QuadraticMap.polar_comm Q f e,
      smul_eq_mul, mul_one, mul_zero, zero_add, add_zero] at hxe hxf
    rw [hxe, hxf, zero_smul, zero_smul, add_zero]
    exact Submodule.zero_mem _
  · rw [eq_top_iff]
    intro z _
    let hpart : V := QuadraticMap.polar Q f z • e + QuadraticMap.polar Q e z • f
    let wpart : V := z + hpart
    have hh : hpart ∈ H := Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩
    have hw : wpart ∈ V' := by
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro u hu
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hu
      have hew : QuadraticMap.polar Q e wpart = 0 := by
        simp only [wpart, hpart, QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
          polar_self_zmod2, hef, smul_eq_mul, mul_one, mul_zero, zero_add]
        exact zmod2_add_self _
      have hfw : QuadraticMap.polar Q f wpart = 0 := by
        simp only [wpart, hpart, QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
          polar_self_zmod2, QuadraticMap.polar_comm Q f e, hef, smul_eq_mul, mul_one, mul_zero,
          add_zero]
        exact zmod2_add_self _
      simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_add_left,
        QuadraticMap.polar_smul_left, hew, hfw, smul_zero, add_zero]
    have hz_eq : hpart + wpart = z := by
      simp only [wpart, ← add_assoc, add_comm hpart z]
      rw [add_assoc, ← two_smul (ZMod 2) hpart]
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [h2, zero_smul, add_zero]
    rw [← hz_eq]
    exact Submodule.add_mem_sup hh hw

private noncomputable def isometryEquivProdHyperbolicPlane {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] (Q : QuadraticForm (ZMod 2) V) {e f : V} (he : Q e = 0)
    (hf : Q f = 0) (hef : QuadraticMap.polar Q e f = 1) :
    ((stdHyperbolicForm 1).prod (Q.restrict
      (LinearMap.BilinForm.orthogonal Q.polarBilin (Submodule.span (ZMod 2) {e, f})))).IsometryEquiv
      Q := by
  set H := Submodule.span (ZMod 2) {e, f}
  set V' := LinearMap.BilinForm.orthogonal Q.polarBilin H
  have hcompl : IsCompl H V' := isCompl_span_pair_orthogonal hef
  have hinj := hyperbolicPlaneMap_injective hef
  have hrange : LinearMap.range (hyperbolicPlaneMap e f) = H := range_hyperbolicPlaneMap e f
  let ψ : (((Fin 1 → ZMod 2) × (Fin 1 → ZMod 2)) × V') →ₗ[ZMod 2] V :=
    { toFun := fun pw ↦ hyperbolicPlaneMap e f pw.1 + pw.2.val
      map_add' := fun x y ↦ by
        rw [Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add]
        exact add_add_add_comm _ _ _ _
      map_smul' := fun a x ↦ by
        rw [Prod.smul_fst, Prod.smul_snd, map_smul, Submodule.coe_smul, RingHom.id_apply,
          smul_add] }
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨p, w⟩ hpw
    have hp_mem : hyperbolicPlaneMap e f p ∈ H := by
      rw [← hrange]; exact LinearMap.mem_range_self _ p
    have hw_eq : hyperbolicPlaneMap e f p = -w.val := eq_neg_of_add_eq_zero_left hpw
    have hbot : hyperbolicPlaneMap e f p ∈ H ⊓ V' := ⟨hp_mem, hw_eq ▸ V'.neg_mem w.property⟩
    rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hbot
    have hp0 : p = 0 := hinj (hbot.trans (map_zero _).symm)
    have hw0 : w = 0 := by
      rw [hbot] at hw_eq
      exact Subtype.ext (neg_eq_zero.mp hw_eq.symm)
    exact Prod.ext hp0 hw0
  have hψ_surj : Function.Surjective ψ := by
    intro z
    obtain ⟨h, hh, u, hu, rfl⟩ := Submodule.mem_sup.mp
      (hcompl.codisjoint.eq_top ▸ Submodule.mem_top : z ∈ H ⊔ V')
    rw [← hrange] at hh
    obtain ⟨p, rfl⟩ := hh
    exact ⟨(p, ⟨u, hu⟩), rfl⟩
  refine ⟨LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩, fun ⟨p, w⟩ ↦ ?_⟩
  change Q (hyperbolicPlaneMap e f p + w.val) = _
  rw [QuadraticMap.map_add Q]
  have hpH : hyperbolicPlaneMap e f p ∈ H := by
    rw [← hrange]; exact LinearMap.mem_range_self _ p
  have hpolar : QuadraticMap.polar Q (hyperbolicPlaneMap e f p) w.val = 0 :=
    (LinearMap.BilinForm.mem_orthogonal_iff.mp w.property) _ hpH
  have hQp : Q (hyperbolicPlaneMap e f p) = stdHyperbolicForm 1 p := by
    dsimp [hyperbolicPlaneMap]
    rw [QuadraticMap.map_add Q, Q.map_smul, Q.map_smul, he, hf, smul_zero, smul_zero,
      zero_add, zero_add, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, hef]
    simp [dotProduct]
  rw [hpolar, add_zero, hQp]
  simp

private lemma nondegenerate_polarBilin_restrict_orthogonal {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] {Q : QuadraticForm (ZMod 2) V} (hB : Q.polarBilin.Nondegenerate)
    {e f : V} (hef : QuadraticMap.polar Q e f = 1) :
    (Q.restrict
      (LinearMap.BilinForm.orthogonal Q.polarBilin
        (Submodule.span (ZMod 2) {e, f}))).polarBilin.Nondegenerate := by
  set H := Submodule.span (ZMod 2) {e, f}
  set V' := LinearMap.BilinForm.orthogonal Q.polarBilin H
  have hcompl := isCompl_span_pair_orthogonal hef
  rw [polarBilin_nondegenerate_iff_zmod2] at hB ⊢
  intro w hw
  ext1
  refine hB w.val fun z ↦ ?_
  obtain ⟨h, hh, u, hu, rfl⟩ := Submodule.mem_sup.mp (hcompl.codisjoint.eq_top ▸ Submodule.mem_top :
    z ∈ H ⊔ V')
  rw [QuadraticMap.polar_add_right]
  have h1 : QuadraticMap.polar Q w.val h = 0 := by
    rw [QuadraticMap.polar_comm]
    exact (LinearMap.BilinForm.mem_orthogonal_iff.mp w.property) h hh
  have h2 : QuadraticMap.polar Q w.val u = 0 := by
    simpa [QuadraticMap.polar] using hw ⟨u, hu⟩
  rw [h1, h2, zero_add]

private lemma finrank_comap_subtype_of_le {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {A B : Submodule (ZMod 2) V} (hAB : A ≤ B) :
    Module.finrank (ZMod 2) (A.comap B.subtype) = Module.finrank (ZMod 2) A := by
  rw [← Submodule.finrank_map_subtype_eq B, Submodule.map_comap_subtype, inf_eq_right.mpr hAB]

private lemma finrank_map_mkQ_of_le {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [FiniteDimensional (ZMod 2) W] {K S : Submodule (ZMod 2) W}
    (hK : Module.finrank (ZMod 2) K = 1) (hKS : K ≤ S) :
    Module.finrank (ZMod 2) (S.map K.mkQ) + 1 = Module.finrank (ZMod 2) S := by
  have hrn := (K.mkQ.comp S.subtype).finrank_range_add_finrank_ker
  have hrange : LinearMap.range (K.mkQ.comp S.subtype) = S.map K.mkQ := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hker : LinearMap.ker (K.mkQ.comp S.subtype) = K.comap S.subtype := by
    ext x
    simp [LinearMap.mem_ker]
  have hker_dim : Module.finrank (ZMod 2) (K.comap S.subtype) = 1 := by
    rw [finrank_comap_subtype_of_le hKS, hK]
  rw [hrange, hker, hker_dim] at hrn
  exact hrn

private lemma finrank_comap_mkQ {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [FiniteDimensional (ZMod 2) W] {K : Submodule (ZMod 2) W}
    (hK : Module.finrank (ZMod 2) K = 1) (U : Submodule (ZMod 2) (W ⧸ K)) :
    Module.finrank (ZMod 2) (U.comap K.mkQ) = Module.finrank (ZMod 2) U + 1 := by
  have hK_le : K ≤ U.comap K.mkQ := fun x hx ↦ by
    simp [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero K).mpr hx]
  have h := finrank_map_mkQ_of_le hK hK_le
  rw [Submodule.map_comap_eq_of_surjective K.mkQ_surjective] at h
  omega

private lemma isometryEquiv_stdHyperbolicForm_of_isTotallyIsotropic_aux (r : ℕ) :
    ∀ {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
      (Q : QuadraticForm (ZMod 2) V), Q.polarBilin.Nondegenerate →
      ∀ {L : Submodule (ZMod 2) V}, Q.IsTotallyIsotropic L →
      Module.finrank (ZMod 2) L = r →
      2 * r = Module.finrank (ZMod 2) V →
      Q.Equivalent (stdHyperbolicForm r) := by
  induction r with
  | zero =>
    intro V _ _ _ Q _ L _ _ hdimV
    have hV0 : Module.finrank (ZMod 2) V = 0 := by omega
    have _ : Subsingleton V := Module.finrank_zero_iff.mp hV0
    have e0 : V ≃ₗ[ZMod 2] ((Fin 0 → ZMod 2) × (Fin 0 → ZMod 2)) :=
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ 0
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun _ ↦ Subsingleton.elim _ _
        map_add' := fun _ _ ↦ (add_zero 0).symm
        map_smul' := fun _ _ ↦ (smul_zero _).symm }
    refine ⟨⟨e0, fun x ↦ ?_⟩⟩
    change stdHyperbolicForm 0 (e0 x) = Q x
    rw [Subsingleton.elim x 0, map_zero, map_zero, map_zero]
  | succ r ih =>
    intro V _ _ _ Q hB L hL hLr hdimV
    have hLne : L ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hLr; omega
    obtain ⟨e, heL, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hLne
    have heQ : Q e = 0 := hL.apply_eq_zero heL
    have heB : ∃ f₀ : V, QuadraticMap.polar Q e f₀ ≠ 0 := by
      by_contra hnot
      push Not at hnot
      exact he0 ((polarBilin_nondegenerate_iff_zmod2 Q).mp hB e hnot)
    obtain ⟨f₀, hf₀⟩ := heB
    have he_f₀ : QuadraticMap.polar Q e f₀ = 1 := (zmod2_ne_zero_iff _).mp hf₀
    let f : V := f₀ + Q f₀ • e
    have hfQ : Q f = 0 := by
      dsimp [f]
      rw [QuadraticMap.map_add Q, Q.map_smul, heQ, smul_zero, add_zero,
        QuadraticMap.polar_smul_right, QuadraticMap.polar_comm Q f₀ e, he_f₀, smul_eq_mul,
        mul_one]
      exact zmod2_add_self _
    have hef : QuadraticMap.polar Q e f = 1 := by
      dsimp [f]
      rw [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, polar_self_zmod2,
        smul_zero, add_zero, he_f₀]
    set H := Submodule.span (ZMod 2) {e, f}
    set V' := LinearMap.BilinForm.orthogonal Q.polarBilin H
    have hB' : (Q.restrict V').polarBilin.Nondegenerate :=
      nondegenerate_polarBilin_restrict_orthogonal hB hef
    set L' : Submodule (ZMod 2) V' := L.comap V'.subtype
    have hL' : (Q.restrict V').IsTotallyIsotropic L' := hL.restrict V'
    let g : L →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun y ↦ QuadraticMap.polar Q f y.val
        map_add' := fun x y ↦ QuadraticMap.polar_add_right Q f x.val y.val
        map_smul' := fun a x ↦ QuadraticMap.polar_smul_right Q a f x.val }
    have hg_surj : LinearMap.range g = ⊤ := by
      rw [eq_top_iff]
      intro a _
      rcases zmod2_eq_zero_or_one a with rfl | rfl
      · exact ⟨0, map_zero g⟩
      · exact ⟨⟨e, heL⟩, by change QuadraticMap.polar Q f e = 1; rw [QuadraticMap.polar_comm, hef]⟩
    have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker g) = r := by
      have hrn := g.finrank_range_add_finrank_ker
      rw [hg_surj, finrank_top, Module.finrank_self, hLr] at hrn
      omega
    have hker_map : (LinearMap.ker g).map L.subtype = V' ⊓ L := by
      ext z
      simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Subtype.exists,
        Submodule.mem_inf]
      constructor
      · rintro ⟨w, hwL, hgw, rfl⟩
        refine ⟨LinearMap.BilinForm.mem_orthogonal_iff.mpr fun u hu ↦ ?_, hwL⟩
        obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hu
        have hgw' : QuadraticMap.polar Q f w = 0 := hgw
        change QuadraticMap.polar Q (a • e + b • f) w = 0
        rw [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_left,
          hL.polar_eq_zero heL hwL, hgw', smul_zero, smul_zero, add_zero]
      · rintro ⟨hzV', hzL⟩
        refine ⟨z, hzL, ?_, rfl⟩
        exact (LinearMap.BilinForm.mem_orthogonal_iff.mp hzV') f
          (Submodule.subset_span (Set.mem_insert_of_mem e (Set.mem_singleton f)))
    have hL'r : Module.finrank (ZMod 2) L' = r := by
      rw [← Submodule.finrank_map_subtype_eq V' L', Submodule.map_comap_subtype, ← hker_map,
        Submodule.finrank_map_subtype_eq]
      exact hker_dim
    have hSplit := isometryEquivProdHyperbolicPlane Q heQ hfQ hef
    have hV'dim : 2 * r = Module.finrank (ZMod 2) V' := by
      have heq := hSplit.toLinearEquiv.finrank_eq
      rw [Module.finrank_prod, finrank_stdHyperbolicSpace 1] at heq
      change 2 * 1 + Module.finrank (ZMod 2) V' = Module.finrank (ZMod 2) V at heq
      omega
    obtain ⟨ihIso⟩ := ih (Q.restrict V') hB' hL' hL'r hV'dim
    let stepIso := (QuadraticMap.IsometryEquiv.prod (QuadraticMap.IsometryEquiv.refl
      (stdHyperbolicForm 1)) ihIso).symm.trans hSplit
    exact ⟨stepIso.symm.trans (isometryEquivStdHyperbolicSucc r).symm⟩

/-- **Hyperbolic classification over $\mathbb{F}_2$**: every finite-dimensional quadratic space
$(V, Q)$ over $\mathbb{F}_2$ with nondegenerate polar form and a totally isotropic subspace $L$
satisfying $2 \dim L = \dim V$ is isometrically equivalent to `stdHyperbolicForm (finrank L)`. -/
theorem equivalent_stdHyperbolicForm_of_isTotallyIsotropic
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (Q : QuadraticForm (ZMod 2) V) (hB : Q.polarBilin.Nondegenerate)
    {L : Submodule (ZMod 2) V} (hL : Q.IsTotallyIsotropic L)
    (hdim : 2 * Module.finrank (ZMod 2) L = Module.finrank (ZMod 2) V) :
    Q.Equivalent (stdHyperbolicForm (Module.finrank (ZMod 2) L)) :=
  isometryEquiv_stdHyperbolicForm_of_isTotallyIsotropic_aux (Module.finrank (ZMod 2) L)
    Q hB hL rfl hdim

/-! ### Singular-vector extension and double counting -/

private lemma exists_isTotallyIsotropic_mem_of_isotropic
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    {Q : QuadraticForm (ZMod 2) V} (hB : Q.polarBilin.Nondegenerate)
    {L : Submodule (ZMod 2) V} (hL : Q.IsTotallyIsotropic L)
    (hdim : 2 * Module.finrank (ZMod 2) L = Module.finrank (ZMod 2) V)
    {v : V} (hv0 : v ≠ 0) (hvQ : Q v = 0) :
    ∃ L' : Submodule (ZMod 2) V,
      Q.IsTotallyIsotropic L' ∧ v ∈ L' ∧
      Module.finrank (ZMod 2) L' = Module.finrank (ZMod 2) L := by
  by_cases hvL : v ∈ L
  · exact ⟨L, hL, hvL, rfl⟩
  · have hle_orth : L ≤ LinearMap.BilinForm.orthogonal Q.polarBilin L := fun x hx ↦
      LinearMap.BilinForm.mem_orthogonal_iff.mpr fun y hy ↦ hL.polar_eq_zero hy hx
    have hdim_orth : Module.finrank (ZMod 2) (LinearMap.BilinForm.orthogonal Q.polarBilin L) =
        Module.finrank (ZMod 2) L := by
      have h := LinearMap.BilinForm.finrank_orthogonal hB L
      omega
    have hL_eq : L = LinearMap.BilinForm.orthogonal Q.polarBilin L :=
      Submodule.eq_of_le_of_finrank_eq hle_orth hdim_orth.symm
    have hv_not_orth : v ∉ LinearMap.BilinForm.orthogonal Q.polarBilin L := by rwa [← hL_eq]
    rw [LinearMap.BilinForm.mem_orthogonal_iff] at hv_not_orth
    push Not at hv_not_orth
    obtain ⟨x, hxL, hxv⟩ := hv_not_orth
    have hvx : QuadraticMap.polar Q v x = 1 := by
      rw [QuadraticMap.polar_comm]
      exact (zmod2_ne_zero_iff _).mp (by simpa using hxv)
    let φ : L →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun y ↦ QuadraticMap.polar Q v y.val
        map_add' := fun a b ↦ QuadraticMap.polar_add_right Q v a.val b.val
        map_smul' := fun c a ↦ QuadraticMap.polar_smul_right Q c v a.val }
    have hφ_surj : LinearMap.range φ = ⊤ := by
      rw [eq_top_iff]
      intro c _
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · exact ⟨0, map_zero φ⟩
      · exact ⟨⟨x, hxL⟩, hvx⟩
    have hL_pos : 1 ≤ Module.finrank (ZMod 2) L := by
      have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hvx
      have hbot : L ≠ ⊥ := fun h ↦ hx0 (by simpa [h] using hxL)
      have _ : Nontrivial L := Submodule.nontrivial_iff_ne_bot.mpr hbot
      exact Module.finrank_pos
    let L₀ : Submodule (ZMod 2) V := (LinearMap.ker φ).map L.subtype
    have hL₀_dim : Module.finrank (ZMod 2) L₀ + 1 = Module.finrank (ZMod 2) L := by
      have hrn := φ.finrank_range_add_finrank_ker
      rw [hφ_surj, finrank_top, Module.finrank_self, add_comm] at hrn
      simpa [L₀, Submodule.finrank_map_subtype_eq] using hrn
    have hL₀_le : L₀ ≤ L := Submodule.map_subtype_le L _
    have hdisj : (ZMod 2 ∙ v) ⊓ L₀ = ⊥ := by
      rw [eq_bot_iff]
      rintro w ⟨hwv, hw0⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hwv
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · simp
      · exact False.elim (hvL (hL₀_le (by simpa using hw0)))
    refine ⟨(ZMod 2 ∙ v) ⊔ L₀, ?_, Submodule.mem_sup_left (Submodule.mem_span_singleton_self v), ?_⟩
    · rw [QuadraticMap.isTotallyIsotropic_iff]
      intro w hw
      obtain ⟨a, ha, y, hy, rfl⟩ := Submodule.mem_sup.mp hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
      obtain ⟨⟨y', hyL⟩, hyker, rfl⟩ := Submodule.mem_map.mp hy
      have hy0 : QuadraticMap.polar Q v y' = 0 := hyker
      simp only [Submodule.coe_subtype]
      rw [QuadraticMap.map_add Q, Q.map_smul, hvQ, smul_zero, zero_add, hL.apply_eq_zero hyL,
        zero_add, QuadraticMap.polar_smul_left, hy0, smul_zero]
    · have hmod := Submodule.finrank_sup_add_finrank_inf_eq (ZMod 2 ∙ v) L₀
      rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hv0] at hmod
      omega

private lemma sum_zmod2 (f : ZMod 2 → ℕ) : (∑ x : ZMod 2, f x) = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]

private lemma card_filter_stdHyperbolicForm_eq_zero (r : ℕ) :
    2 * (Finset.univ.filter fun p : (Fin r → ZMod 2) × (Fin r → ZMod 2) ↦
      stdHyperbolicForm r p = 0).card = 2 ^ (2 * r) + 2 ^ r := by
  induction r with
  | zero =>
    have h1 : (Finset.univ.filter fun p : (Fin 0 → ZMod 2) × (Fin 0 → ZMod 2) ↦
        stdHyperbolicForm 0 p = 0).card = 1 := by
      rw [Finset.card_eq_one]
      exact ⟨0, Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, fun p _ ↦ Subsingleton.elim p 0⟩⟩
    rw [h1]
    norm_num
  | succ r ih =>
    let e : ((Fin (r + 1) → ZMod 2) × (Fin (r + 1) → ZMod 2)) ≃
        (ZMod 2 × ZMod 2) × ((Fin r → ZMod 2) × (Fin r → ZMod 2)) :=
      (isometryEquivStdHyperbolicSucc r).toEquiv.trans
        ((Equiv.prodCongr (Equiv.funUnique (Fin 1) (ZMod 2))
          (Equiv.funUnique (Fin 1) (ZMod 2))).prodCongr (Equiv.refl _))
    have he_val : ∀ p, stdHyperbolicForm (r + 1) p =
        (e p).1.1 * (e p).1.2 + stdHyperbolicForm r (e p).2 := fun p ↦ by
      have hm := ((isometryEquivStdHyperbolicSucc r).map_app p).symm
      change stdHyperbolicForm (r + 1) p =
        stdHyperbolicForm 1 (isometryEquivStdHyperbolicSucc r p).1 +
          stdHyperbolicForm r (isometryEquivStdHyperbolicSucc r p).2 at hm
      rw [hm]
      simp [e, dotProduct]
    have hbij : (Finset.univ.filter fun p : (Fin (r + 1) → ZMod 2) × (Fin (r + 1) → ZMod 2) ↦
          stdHyperbolicForm (r + 1) p = 0).card =
        (Finset.univ.filter fun q : (ZMod 2 × ZMod 2) × ((Fin r → ZMod 2) × (Fin r → ZMod 2)) ↦
          q.1.1 * q.1.2 + stdHyperbolicForm r q.2 = 0).card :=
      Finset.card_bij (fun p _ ↦ e p)
        (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [← he_val]; exact (Finset.mem_filter.mp hp).2⟩)
        (fun _ _ _ _ h ↦ e.injective h)
        (fun q hq ↦ ⟨e.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [he_val, e.apply_symm_apply]; exact (Finset.mem_filter.mp hq).2⟩,
          e.apply_symm_apply q⟩)
    rw [hbij, Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [sum_zmod2]
    simp only [mul_zero, mul_one, zero_add]
    set N₀ := ∑ w : (Fin r → ZMod 2) × (Fin r → ZMod 2), if stdHyperbolicForm r w = 0 then 1 else 0
    set N₁ := ∑ w : (Fin r → ZMod 2) × (Fin r → ZMod 2),
      if 1 + stdHyperbolicForm r w = 0 then 1 else 0
    have hsum : N₀ + N₁ = 2 ^ (2 * r) := by
      have hconst : ∀ w : (Fin r → ZMod 2) × (Fin r → ZMod 2),
          (if stdHyperbolicForm r w = 0 then 1 else 0) +
            (if 1 + stdHyperbolicForm r w = 0 then 1 else 0) = 1 := fun w ↦ by
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        rcases zmod2_eq_zero_or_one (stdHyperbolicForm r w) with h | h <;> simp [h, h11]
      have htot : (∑ w : (Fin r → ZMod 2) × (Fin r → ZMod 2),
            ((if stdHyperbolicForm r w = 0 then 1 else 0) +
              (if 1 + stdHyperbolicForm r w = 0 then 1 else 0))) =
          ∑ _w : (Fin r → ZMod 2) × (Fin r → ZMod 2), 1 :=
        Finset.sum_congr rfl fun w _ ↦ hconst w
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
        Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_add,
        ← two_mul] at htot
      exact htot
    rw [Finset.card_filter] at ih
    change 2 * N₀ = 2 ^ (2 * r) + 2 ^ r at ih
    rw [show 2 * (r + 1) = 2 * r + 2 by omega, pow_add, pow_succ]
    omega

private lemma card_filter_stdHyperbolicForm_ne_zero_and_eq_zero {r : ℕ} (hr : 1 ≤ r) :
    (Finset.univ.filter fun p : (Fin r → ZMod 2) × (Fin r → ZMod 2) ↦
      p ≠ 0 ∧ stdHyperbolicForm r p = 0).card = (2 ^ r - 1) * (2 ^ (r - 1) + 1) := by
  let S₀ := Finset.univ.filter fun p : (Fin r → ZMod 2) × (Fin r → ZMod 2) ↦
    stdHyperbolicForm r p = 0
  let Snz := Finset.univ.filter fun p : (Fin r → ZMod 2) × (Fin r → ZMod 2) ↦
    p ≠ 0 ∧ stdHyperbolicForm r p = 0
  have h0 : (0 : (Fin r → ZMod 2) × (Fin r → ZMod 2)) ∈ S₀ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
  have hSnz : Snz = S₀.erase 0 := by ext p; simp [Snz, S₀, Finset.mem_erase, and_comm]
  change Snz.card = _
  rw [hSnz, Finset.card_erase_of_mem h0]
  have hS0 : 2 * S₀.card = 2 ^ (2 * r) + 2 ^ r := card_filter_stdHyperbolicForm_eq_zero r
  have hS0_pos : 1 ≤ S₀.card := Finset.card_pos.mpr ⟨0, h0⟩
  have h1r : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
  have hpow1 : 2 ^ r = 2 * 2 ^ (r - 1) := by rw [← pow_succ', Nat.sub_add_cancel hr]
  have hpow2 : 2 ^ (2 * r) = 2 * (2 ^ r * 2 ^ (r - 1)) := by
    rw [show 2 * r = r + r by omega, pow_add, hpow1]
    ring
  have hprod : 2 * ((2 ^ r - 1) * (2 ^ (r - 1) + 1) + 1) = 2 ^ (2 * r) + 2 ^ r := by
    zify [h1r]
    rw [show (2 : ℤ) ^ (2 * r) = (2 : ℤ) * ((2 : ℤ) ^ r * (2 : ℤ) ^ (r - 1)) by
      exact_mod_cast hpow2]
    rw [show (2 : ℤ) ^ r = 2 * (2 : ℤ) ^ (r - 1) by exact_mod_cast hpow1]
    ring
  omega

private noncomputable def maxTI {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (Q : QuadraticForm (ZMod 2) V) (r : ℕ) :
    Finset (Submodule (ZMod 2) V) :=
  have _ : Finite V := Finite.of_equiv _ (Module.finBasis (ZMod 2) V).equivFun.symm.toEquiv
  have _ : Finite (Submodule (ZMod 2) V) :=
    Finite.of_injective SetLike.coe SetLike.coe_injective
  (Set.toFinite {U : Submodule (ZMod 2) V |
    Q.IsTotallyIsotropic U ∧ Module.finrank (ZMod 2) U = r}).toFinset

private lemma mem_maxTI_iff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {Q : QuadraticForm (ZMod 2) V} {r : ℕ}
    {U : Submodule (ZMod 2) V} :
    U ∈ maxTI Q r ↔ Q.IsTotallyIsotropic U ∧ Module.finrank (ZMod 2) U = r := by
  rw [maxTI, Set.Finite.mem_toFinset]
  rfl

private noncomputable def maxTIMem {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (Q : QuadraticForm (ZMod 2) V) (r : ℕ) (v : V) :
    Finset (Submodule (ZMod 2) V) :=
  have _ : Finite V := Finite.of_equiv _ (Module.finBasis (ZMod 2) V).equivFun.symm.toEquiv
  have _ : Finite (Submodule (ZMod 2) V) :=
    Finite.of_injective SetLike.coe SetLike.coe_injective
  (Set.toFinite {U : Submodule (ZMod 2) V |
    Q.IsTotallyIsotropic U ∧ Module.finrank (ZMod 2) U = r ∧ v ∈ U}).toFinset

private lemma mem_maxTIMem_iff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {Q : QuadraticForm (ZMod 2) V} {r : ℕ} {v : V}
    {U : Submodule (ZMod 2) V} :
    U ∈ maxTIMem Q r v ↔ Q.IsTotallyIsotropic U ∧ Module.finrank (ZMod 2) U = r ∧ v ∈ U := by
  rw [maxTIMem, Set.Finite.mem_toFinset]
  rfl

private lemma card_maxTI_eq_of_isometryEquiv {V₁ V₂ : Type*} [AddCommGroup V₁]
    [Module (ZMod 2) V₁] [FiniteDimensional (ZMod 2) V₁] [AddCommGroup V₂]
    [Module (ZMod 2) V₂] [FiniteDimensional (ZMod 2) V₂]
    {Q₁ : QuadraticForm (ZMod 2) V₁} {Q₂ : QuadraticForm (ZMod 2) V₂}
    (e : Q₁.IsometryEquiv Q₂) (r : ℕ) :
    (maxTI Q₁ r).card = (maxTI Q₂ r).card := by
  classical
  refine Finset.card_bij (fun U _ ↦ U.map e.toLinearEquiv.toLinearMap) ?_ ?_ ?_
  · intro U hU
    obtain ⟨hU_iso, hU_dim⟩ := mem_maxTI_iff.mp hU
    refine mem_maxTI_iff.mpr ⟨?_, ?_⟩
    · rw [QuadraticMap.isTotallyIsotropic_iff]
      rintro y ⟨x, hx, rfl⟩
      rw [LinearEquiv.coe_toLinearMap, IsometryEquiv.coe_toLinearEquiv, e.map_app]
      exact hU_iso.apply_eq_zero hx
    · rw [LinearEquiv.finrank_map_eq, hU_dim]
  · intro U₁ _ U₂ _ hEq
    ext x
    simpa [Submodule.mem_map_equiv] using
      congrArg (fun W : Submodule (ZMod 2) V₂ ↦ e.toLinearEquiv x ∈ W) hEq
  · intro W hW
    obtain ⟨hW_iso, hW_dim⟩ := mem_maxTI_iff.mp hW
    refine ⟨W.map e.toLinearEquiv.symm.toLinearMap, mem_maxTI_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [QuadraticMap.isTotallyIsotropic_iff]
      rintro x ⟨y, hy, rfl⟩
      rw [LinearEquiv.coe_toLinearMap, ← e.map_app,
        show e (e.toLinearEquiv.symm y) = y from e.apply_symm_apply y]
      exact hW_iso.apply_eq_zero hy
    · rw [LinearEquiv.finrank_map_eq, hW_dim]
    · ext y
      simp [Submodule.mem_map_equiv]

private lemma le_orthogonal_span_singleton_of_mem {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {Q : QuadraticForm (ZMod 2) V} {U : Submodule (ZMod 2) V} (hU : Q.IsTotallyIsotropic U)
    {v : V} (hv : v ∈ U) :
    U ≤ LinearMap.BilinForm.orthogonal Q.polarBilin (ZMod 2 ∙ v) := by
  intro x hx
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro y hy
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_smul_left,
    hU.polar_eq_zero hv hx, smul_zero]

private lemma polar_lift_mk {R M P : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup P]
    [Module R M] [Module R P] {Q : QuadraticMap R M P} {N : Submodule R M}
    (hN : N ≤ Q.radical) (x y : M) :
    QuadraticMap.polar (Q.lift N hN) (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      QuadraticMap.polar Q x y := by
  rw [QuadraticMap.polar, ← Submodule.Quotient.mk_add N, QuadraticMap.lift_mk,
    QuadraticMap.lift_mk, QuadraticMap.lift_mk, ← QuadraticMap.polar]

private lemma card_maxTI_filter_mem_eq_pred {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {Q : QuadraticForm (ZMod 2) V}
    (hB : Q.polarBilin.Nondegenerate) {L : Submodule (ZMod 2) V}
    (hL : Q.IsTotallyIsotropic L) {r : ℕ} (hr : 1 ≤ r) (hLr : Module.finrank (ZMod 2) L = r)
    (hdim : 2 * r = Module.finrank (ZMod 2) V) {v : V} (hv0 : v ≠ 0) (hvQ : Q v = 0) :
    (maxTIMem Q r v).card = (maxTI (stdHyperbolicForm (r - 1)) (r - 1)).card := by
  classical
  set W := LinearMap.BilinForm.orthogonal Q.polarBilin (ZMod 2 ∙ v)
  have hvW : v ∈ W := LinearMap.BilinForm.mem_orthogonal_iff.mpr fun x hx ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_smul_left,
      polar_self_zmod2, smul_zero]
  let K : Submodule (ZMod 2) W := (ZMod 2 ∙ v).comap W.subtype
  have hK_eq : K = ZMod 2 ∙ ⟨v, hvW⟩ := by
    ext ⟨w, hw⟩; simp [K, Submodule.mem_span_singleton, Subtype.ext_iff]
  have hK_dim : Module.finrank (ZMod 2) K = 1 := by
    rw [hK_eq, finrank_span_singleton]; exact fun h ↦ hv0 (congrArg Subtype.val h)
  let qW := Q.restrict W
  have hK_rad : K ≤ qW.radical := by
    intro x hx
    rw [QuadraticMap.mem_radical_iff']
    rw [hK_eq, Submodule.mem_span_singleton] at hx
    obtain ⟨c, rfl⟩ := hx
    refine ⟨by simp [qW, Q.map_smul, hvQ], fun y ↦ ?_⟩
    change Q (c • v + y.val) = Q y.val
    have hy_orth : QuadraticMap.polar Q v y.val = 0 := by
      rw [← QuadraticMap.polarBilin_apply_apply]
      exact (LinearMap.BilinForm.mem_orthogonal_iff.mp y.property) v
        (Submodule.mem_span_singleton_self v)
    rw [QuadraticMap.map_add Q, Q.map_smul, hvQ, smul_zero, zero_add, QuadraticMap.polar_smul_left,
      hy_orth, smul_zero, add_zero]
  let V' := W ⧸ K
  let Q' : QuadraticForm (ZMod 2) V' := qW.lift K hK_rad
  have hW_dim : Module.finrank (ZMod 2) W = 2 * r - 1 := by
    have h := LinearMap.BilinForm.finrank_orthogonal hB (ZMod 2 ∙ v)
    rw [finrank_span_singleton hv0, ← hdim] at h
    exact h
  have hV'_dim : Module.finrank (ZMod 2) V' = 2 * (r - 1) := by
    have h := Submodule.finrank_quotient_add_finrank K
    rw [hK_dim, hW_dim] at h
    change Module.finrank (ZMod 2) V' + 1 = 2 * r - 1 at h
    omega
  have hB' : Q'.polarBilin.Nondegenerate := by
    rw [polarBilin_nondegenerate_iff_zmod2]
    intro z hz
    obtain ⟨w, rfl⟩ := K.mkQ_surjective z
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have hw_orth : w.val ∈ LinearMap.BilinForm.orthogonal Q.polarBilin W := by
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro u hu
      have h0 := hz (K.mkQ ⟨u, hu⟩)
      change QuadraticMap.polar (qW.lift K hK_rad)
        (Submodule.Quotient.mk w) (Submodule.Quotient.mk ⟨u, hu⟩) = 0 at h0
      rw [polar_lift_mk] at h0
      change QuadraticMap.polar Q w.val u = 0 at h0
      rw [QuadraticMap.polar_comm] at h0
      exact h0
    rwa [LinearMap.BilinForm.orthogonal_orthogonal hB (polarBilin_isRefl_zmod2 Q) (ZMod 2 ∙ v)]
      at hw_orth
  obtain ⟨Lv, hLv_iso, hvLv, hLv_dim⟩ :=
    exists_isTotallyIsotropic_mem_of_isotropic hB hL (hLr.symm ▸ hdim) hv0 hvQ
  rw [hLr] at hLv_dim
  let L' : Submodule (ZMod 2) V' := (Lv.comap W.subtype).map K.mkQ
  have hL'_iso : Q'.IsTotallyIsotropic L' := by
    rw [QuadraticMap.isTotallyIsotropic_iff]
    rintro z ⟨x, hx, rfl⟩
    exact hLv_iso.apply_eq_zero hx
  have hK_le_Lv : K ≤ Lv.comap W.subtype := fun x hx ↦ by
    rw [hK_eq, Submodule.mem_span_singleton] at hx; obtain ⟨c, rfl⟩ := hx; exact Lv.smul_mem c hvLv
  have hL'_dim : Module.finrank (ZMod 2) L' = r - 1 := by
    have h1 := finrank_map_mkQ_of_le hK_dim hK_le_Lv
    rw [finrank_comap_subtype_of_le (le_orthogonal_span_singleton_of_mem hLv_iso hvLv),
      hLv_dim] at h1
    have h1' : Module.finrank (ZMod 2) L' + 1 = r := h1
    exact Nat.eq_sub_of_add_eq h1'
  obtain ⟨e'⟩ := equivalent_stdHyperbolicForm_of_isTotallyIsotropic Q' hB' hL'_iso
    (by rw [hL'_dim, hV'_dim])
  rw [hL'_dim] at e'
  rw [← card_maxTI_eq_of_isometryEquiv e' (r - 1)]
  refine Finset.card_bij (fun U _ ↦ (U.comap W.subtype).map K.mkQ) ?_ ?_ ?_
  · intro U hU
    rw [mem_maxTIMem_iff] at hU
    obtain ⟨hU_iso, hU_dim, hvU⟩ := hU
    have hU_le_W : U ≤ W := le_orthogonal_span_singleton_of_mem hU_iso hvU
    have hK_le_U : K ≤ U.comap W.subtype := fun x hx ↦ by
      rw [hK_eq, Submodule.mem_span_singleton] at hx; obtain ⟨c, rfl⟩ := hx; exact U.smul_mem c hvU
    refine mem_maxTI_iff.mpr ⟨?_, ?_⟩
    · rw [QuadraticMap.isTotallyIsotropic_iff]
      rintro z ⟨x, hx, rfl⟩
      exact hU_iso.apply_eq_zero hx
    · have h1 := finrank_map_mkQ_of_le hK_dim hK_le_U
      rw [finrank_comap_subtype_of_le hU_le_W, hU_dim] at h1
      have h1' : Module.finrank (ZMod 2) ((U.comap W.subtype).map K.mkQ) + 1 = r := h1
      exact Nat.eq_sub_of_add_eq h1'
  · intro U₁ hU₁ U₂ hU₂ hEq
    rw [mem_maxTIMem_iff] at hU₁ hU₂
    have hK_le₁ : K ≤ U₁.comap W.subtype := fun x hx ↦ by
      rw [hK_eq, Submodule.mem_span_singleton] at hx; obtain ⟨c, rfl⟩ := hx
      exact U₁.smul_mem c hU₁.2.2
    have hK_le₂ : K ≤ U₂.comap W.subtype := fun x hx ↦ by
      rw [hK_eq, Submodule.mem_span_singleton] at hx; obtain ⟨c, rfl⟩ := hx
      exact U₂.smul_mem c hU₂.2.2
    have hcomap : U₁.comap W.subtype = U₂.comap W.subtype := by
      have hc := congrArg (Submodule.comap K.mkQ) hEq
      rwa [Submodule.comap_map_eq_self (by simpa [Submodule.ker_mkQ] using hK_le₁),
        Submodule.comap_map_eq_self (by simpa [Submodule.ker_mkQ] using hK_le₂)] at hc
    have hmap := congrArg (Submodule.map W.subtype) hcomap
    have hU₁_le : U₁ ≤ W := le_orthogonal_span_singleton_of_mem hU₁.1 hU₁.2.2
    have hU₂_le : U₂ ≤ W := le_orthogonal_span_singleton_of_mem hU₂.1 hU₂.2.2
    rwa [Submodule.map_comap_subtype, Submodule.map_comap_subtype,
      inf_eq_right.mpr hU₁_le, inf_eq_right.mpr hU₂_le] at hmap
  · intro U' hU'
    obtain ⟨hU'_iso, hU'_dim⟩ := mem_maxTI_iff.mp hU'
    let U : Submodule (ZMod 2) V := (U'.comap K.mkQ).map W.subtype
    have hvU : v ∈ U := ⟨⟨v, hvW⟩, by
      change ⟨v, hvW⟩ ∈ U'.comap K.mkQ
      rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero K).mpr]
      · exact U'.zero_mem
      · rw [hK_eq]; exact Submodule.mem_span_singleton_self _, rfl⟩
    have hU_iso : Q.IsTotallyIsotropic U := by
      rw [QuadraticMap.isTotallyIsotropic_iff]
      rintro x ⟨y, hy, rfl⟩
      exact hU'_iso.apply_eq_zero hy
    have hU_dim : Module.finrank (ZMod 2) U = r := by
      rw [Submodule.finrank_map_subtype_eq, finrank_comap_mkQ hK_dim U', hU'_dim]
      omega
    refine ⟨U, mem_maxTIMem_iff.mpr ⟨hU_iso, hU_dim, hvU⟩, ?_⟩
    rw [show U.comap W.subtype = U'.comap K.mkQ from
      Submodule.comap_map_eq_of_injective W.injective_subtype _,
      Submodule.map_comap_eq_of_surjective K.mkQ_surjective]

private lemma card_maxTI_stdHyperbolicForm_pos (r : ℕ) :
    0 < (maxTI (stdHyperbolicForm r) r).card :=
  Finset.card_pos.mpr ⟨stdHyperbolicLeft r,
    mem_maxTI_iff.mpr ⟨stdHyperbolicLeft_isTotallyIsotropic r, finrank_stdHyperbolicLeft r⟩⟩

private lemma card_maxTI_stdHyperbolicForm_succ {r : ℕ} (hr : 1 ≤ r) :
    (maxTI (stdHyperbolicForm r) r).card =
      (2 ^ (r - 1) + 1) * (maxTI (stdHyperbolicForm (r - 1)) (r - 1)).card := by
  classical
  let M_r := maxTI (stdHyperbolicForm r) r
  let Snz := Finset.univ.filter fun p : (Fin r → ZMod 2) × (Fin r → ZMod 2) ↦
    p ≠ 0 ∧ stdHyperbolicForm r p = 0
  have hLHS : ∑ U ∈ M_r, (Snz.filter fun v ↦ v ∈ U).card = M_r.card * (2 ^ r - 1) := by
    have hU : ∀ U ∈ M_r, (Snz.filter fun v ↦ v ∈ U).card = 2 ^ r - 1 := by
      intro U hU_mem
      obtain ⟨hU_iso, hU_dim⟩ := mem_maxTI_iff.mp hU_mem
      have hcard_U : Fintype.card U = 2 ^ r := by
        rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2),
          Nat.card_zmod, hU_dim]
      have hbij : (Snz.filter fun v ↦ v ∈ U).card = (Finset.univ.erase (0 : U)).card := by
        refine Finset.card_bij (fun v hv ↦ ⟨v, (Finset.mem_filter.mp hv).2⟩) ?_ ?_ ?_
        · intro v hv
          rw [Finset.mem_filter, Finset.mem_filter] at hv
          exact Finset.mem_erase.mpr
            ⟨fun h0 ↦ hv.1.2.1 (congrArg Subtype.val h0), Finset.mem_univ _⟩
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro u hu
          rw [Finset.mem_erase] at hu
          refine ⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun h0 ↦ hu.1 (Subtype.ext h0), hU_iso.apply_eq_zero u.property⟩, u.property⟩, by simp⟩
      rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard_U]
    rw [Finset.sum_congr rfl hU, Finset.sum_const, smul_eq_mul]
  have hRHS : ∑ U ∈ M_r, (Snz.filter fun v ↦ v ∈ U).card =
      Snz.card * (maxTI (stdHyperbolicForm (r - 1)) (r - 1)).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hv : ∀ v ∈ Snz, (∑ U ∈ M_r, if v ∈ U then 1 else 0) =
        (maxTI (stdHyperbolicForm (r - 1)) (r - 1)).card := by
      intro v hv_mem
      rw [← Finset.card_filter]
      rw [Finset.mem_filter] at hv_mem
      have hfil : (M_r.filter fun U ↦ v ∈ U) = maxTIMem (stdHyperbolicForm r) r v := by
        ext U; simp [M_r, mem_maxTI_iff, mem_maxTIMem_iff, and_assoc]
      rw [hfil]
      exact card_maxTI_filter_mem_eq_pred (nondegenerate_polarBilin_stdHyperbolicForm r)
        (stdHyperbolicLeft_isTotallyIsotropic r) hr (finrank_stdHyperbolicLeft r)
        (finrank_stdHyperbolicSpace r).symm hv_mem.2.1 hv_mem.2.2
    rw [Finset.sum_congr rfl hv, Finset.sum_const, smul_eq_mul]
  have hSnz : Snz.card = (2 ^ r - 1) * (2 ^ (r - 1) + 1) :=
    card_filter_stdHyperbolicForm_ne_zero_and_eq_zero hr
  have hpos : 0 < 2 ^ r - 1 := by
    have hpow : 2 ≤ 2 ^ r := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hr
    omega
  have hmul : M_r.card * (2 ^ r - 1) =
      ((2 ^ (r - 1) + 1) * (maxTI (stdHyperbolicForm (r - 1)) (r - 1)).card) * (2 ^ r - 1) := by
    rw [← hLHS, hRHS, hSnz]; ring
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

/-- **Hyperbolic avoidance by double counting**: in any finite-dimensional quadratic space
$(V, Q)$ over $\mathbb{F}_2$ with nondegenerate polar form and a totally isotropic subspace $L$
satisfying $2 \dim L = \dim V$ with $r = \dim L \ge 1$, any finite set $S \subseteq V \setminus
\{0\}$ of cardinality strictly less than $2^{r - 1} + 1$ is disjoint from at least one
$r$-dimensional totally isotropic subspace of $V$. -/
theorem exists_isTotallyIsotropic_disjoint_of_card_lt
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (Q : QuadraticForm (ZMod 2) V) (hB : Q.polarBilin.Nondegenerate)
    {L : Submodule (ZMod 2) V} (hL : Q.IsTotallyIsotropic L)
    (hdim : 2 * Module.finrank (ZMod 2) L = Module.finrank (ZMod 2) V)
    (hr : 1 ≤ Module.finrank (ZMod 2) L) {S : Finset V}
    (hS0 : ∀ v ∈ S, v ≠ 0) (hScard : S.card < 2 ^ (Module.finrank (ZMod 2) L - 1) + 1) :
    ∃ U : Submodule (ZMod 2) V,
      Q.IsTotallyIsotropic U ∧ Module.finrank (ZMod 2) U = Module.finrank (ZMod 2) L ∧
      ∀ v ∈ S, v ∉ U := by
  classical
  set r := Module.finrank (ZMod 2) L
  obtain ⟨e⟩ := equivalent_stdHyperbolicForm_of_isTotallyIsotropic Q hB hL hdim
  let S' : Finset ((Fin r → ZMod 2) × (Fin r → ZMod 2)) :=
    (S.image e.toLinearEquiv).filter fun w ↦ w ≠ 0 ∧ stdHyperbolicForm r w = 0
  have hS'_card : S'.card < 2 ^ (r - 1) + 1 :=
    (Finset.card_filter_le _ _).trans_lt ((Finset.card_image_le).trans_lt hScard)
  let M_r := maxTI (stdHyperbolicForm r) r
  let m_pred := (maxTI (stdHyperbolicForm (r - 1)) (r - 1)).card
  have hm_pos : 0 < m_pred := card_maxTI_stdHyperbolicForm_pos (r - 1)
  have hM_eq : M_r.card = (2 ^ (r - 1) + 1) * m_pred := card_maxTI_stdHyperbolicForm_succ hr
  have hlt_count : ∑ w ∈ S', (M_r.filter fun U ↦ w ∈ U).card < M_r.card := by
    have hw : ∀ w ∈ S', (M_r.filter fun U ↦ w ∈ U).card = m_pred := by
      intro w hw_mem
      rw [Finset.mem_filter] at hw_mem
      have hfil : (M_r.filter fun U ↦ w ∈ U) = maxTIMem (stdHyperbolicForm r) r w := by
        ext U; simp [M_r, mem_maxTI_iff, mem_maxTIMem_iff, and_assoc]
      rw [hfil]
      exact card_maxTI_filter_mem_eq_pred (nondegenerate_polarBilin_stdHyperbolicForm r)
        (stdHyperbolicLeft_isTotallyIsotropic r) hr (finrank_stdHyperbolicLeft r)
        (finrank_stdHyperbolicSpace r).symm hw_mem.2.1 hw_mem.2.2
    rw [Finset.sum_congr rfl hw, Finset.sum_const, smul_eq_mul, hM_eq]
    exact Nat.mul_lt_mul_of_pos_right hS'_card hm_pos
  have hex : ∃ U ∈ M_r, ∀ w ∈ S', w ∉ U := by
    by_contra hnot
    push Not at hnot
    have hsum_ge : M_r.card ≤ ∑ U ∈ M_r, (S'.filter fun w ↦ w ∈ U).card := by
      calc M_r.card = ∑ _U ∈ M_r, 1 := by simp
        _ ≤ ∑ U ∈ M_r, (S'.filter fun w ↦ w ∈ U).card := Finset.sum_le_sum fun U hU ↦ by
          obtain ⟨w, hwS, hwU⟩ := hnot U hU
          exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hwS, hwU⟩⟩
    have hswap : ∑ U ∈ M_r, (S'.filter fun w ↦ w ∈ U).card =
        ∑ w ∈ S', (M_r.filter fun U ↦ w ∈ U).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    omega
  obtain ⟨U', hU'_mem, hU'_avoid⟩ := hex
  obtain ⟨hU'_iso, hU'_dim⟩ := mem_maxTI_iff.mp hU'_mem
  refine ⟨U'.map e.toLinearEquiv.symm.toLinearMap, ?_, ?_, fun v hvS hvU ↦ ?_⟩
  · rw [QuadraticMap.isTotallyIsotropic_iff]
    rintro x ⟨w, hw, rfl⟩
    rw [LinearEquiv.coe_toLinearMap, ← e.map_app,
      show e (e.toLinearEquiv.symm w) = w from e.apply_symm_apply w]
    exact hU'_iso.apply_eq_zero hw
  · rw [LinearEquiv.finrank_map_eq, hU'_dim]
  · have hevU' : e v ∈ U' := by
      obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.mp hvU
      have hvw : e v = w := by
        change e.toLinearEquiv.symm w = v at hwv
        rw [← hwv]
        exact e.apply_symm_apply w
      rwa [hvw]
    have hev0 : e v ≠ 0 :=
      fun h0 ↦ hS0 v hvS (e.toLinearEquiv.injective (h0.trans (map_zero _).symm))
    exact hU'_avoid _ (Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ hvS, hev0, hU'_iso.apply_eq_zero hevU'⟩) hevU'

end HyperbolicZModTwo

/-! ### Type II Gilbert–Varshamov existence theorem and concrete witnesses -/

section TypeIIGilbertVarshamov

private def extendedHammingEightMatrix : Matrix (Fin 4) (Fin 8) (ZMod 2) :=
  Matrix.of fun i j ↦
    if j.val < 4 then (if i.val = j.val then 1 else 0)
    else (if i.val + 4 = j.val then 0 else 1)

private noncomputable def extendedHammingEightCode : LinearCode (ZMod 2) (Fin 8) :=
  extendedHammingEightMatrix.generatedBy

private lemma linearIndependent_extendedHammingEightMatrix :
    LinearIndependent (ZMod 2) extendedHammingEightMatrix.row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hi := congrFun hg ⟨i.val, by omega⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply,
    extendedHammingEightMatrix, Pi.zero_apply] at hi
  rw [Finset.sum_eq_single i] at hi
  · simpa [i.isLt] using hi
  · intro j _ hji
    have hne : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
    simp [i.isLt, hne]
  · intro hi_mem
    exact False.elim (hi_mem (Finset.mem_univ i))

private lemma finrank_extendedHammingEightCode :
    Module.finrank (ZMod 2) extendedHammingEightCode = 4 := by
  rw [extendedHammingEightCode, Matrix.finrank_generatedBy,
    linearIndependent_extendedHammingEightMatrix.rank_matrix, Fintype.card_fin]

private lemma isTypeII_extendedHammingEightCode :
    BinaryCode.IsTypeII extendedHammingEightCode := by
  have hDE : BinaryCode.IsDoublyEven extendedHammingEightCode := by
    rw [extendedHammingEightCode, BinaryCode.isDoublyEven_generatedBy_iff]
    exact ⟨fun r ↦ by fin_cases r <;> decide, by decide⟩
  have hSD : extendedHammingEightCode.IsSelfDual :=
    Submodule.isSelfDual_iff_isSelfOrthogonal_and_two_mul_finrank_eq.mpr
      ⟨hDE.isSelfOrthogonal, by rw [finrank_extendedHammingEightCode, Fintype.card_fin]⟩
  exact hDE.isTypeII hSD

private lemma hammingMinDist_extendedHammingEightCode :
    (extendedHammingEightCode : Set (Fin 8 → ZMod 2)).hammingMinDist = 4 := by
  have hne : extendedHammingEightCode ≠ ⊥ := fun hbot ↦ by
    have h4 := finrank_extendedHammingEightCode
    rw [hbot, finrank_bot] at h4; omega
  have hadd : extendedHammingEightCode.toAddSubgroup ≠ ⊥ :=
    fun h ↦ hne (Submodule.toAddSubgroup_injective h)
  have hw0 : ∀ c ∈ extendedHammingEightCode, c ≠ 0 → 4 ≤ hammingNorm c := by
    intro c hc hc0
    obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hc
    have ha0 : a ≠ 0 := by rintro rfl; simp at hc0
    exact (by decide : ∀ v : Fin 4 → ZMod 2, v ≠ 0 →
      4 ≤ hammingNorm (v ᵥ* extendedHammingEightMatrix)) a ha0
  exact le_antisymm
    ((Set.hammingMinDist_le_hammingNorm extendedHammingEightCode.zero_mem
      (Matrix.row_mem_generatedBy extendedHammingEightMatrix 0) (by decide)).trans_eq (by decide))
    ((Set.le_hammingMinDist_iff_hammingNorm hadd).mpr hw0)

private lemma exists_typeII_code_mul_eight :
    ∀ m : ℕ, 1 ≤ m →
      ∃ C : LinearCode (ZMod 2) (Fin (8 * m)),
        BinaryCode.IsTypeII C ∧ Module.finrank (ZMod 2) C = 4 * m
  | 0, hm => False.elim (by omega)
  | 1, _ =>
    ⟨extendedHammingEightCode, isTypeII_extendedHammingEightCode, finrank_extendedHammingEightCode⟩
  | m + 2, _ => by
    obtain ⟨C, hC_II, hC_dim⟩ := exists_typeII_code_mul_eight (m + 1) (by omega)
    let e : Fin (8 * (m + 2)) ≃ Fin (8 * (m + 1)) ⊕ Fin 8 :=
      (finCongr (by omega : 8 * (m + 2) = 8 * (m + 1) + 8)).trans finSumFinEquiv.symm
    refine ⟨reindex (C.directSum extendedHammingEightCode) e,
      (hC_II.directSum isTypeII_extendedHammingEightCode).of_isPermutationEquivalent
        (isPermutationEquivalent_reindex _ e).symm, ?_⟩
    rw [finrank_reindex, Submodule.finrank_directSum, hC_dim, finrank_extendedHammingEightCode]
    omega

private lemma zmod2_half_add_eq (a b ab m : ℕ) (ha : Even a) (hb : Even b)
    (heq : ab + 2 * m = a + b) :
    ((ab / 2 : ℕ) : ZMod 2) = ((a / 2 : ℕ) : ZMod 2) + ((b / 2 : ℕ) : ZMod 2) + (m : ZMod 2) := by
  obtain ⟨a', ha'⟩ := ha
  obtain ⟨b', hb'⟩ := hb
  have hm : m ≤ a' + b' := by omega
  rw [show ab = 2 * (a' + b' - m) by omega, show a = 2 * a' by omega, show b = 2 * b' by omega,
    Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide),
    Nat.mul_div_cancel_left _ (by decide)]
  have hcast : ((a' + b' - m : ℕ) : ZMod 2) + (m : ZMod 2) = (a' : ZMod 2) + (b' : ZMod 2) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel hm, Nat.cast_add]
  rw [← hcast, add_assoc, zmod2_add_self (m : ZMod 2), add_zero]

private lemma qaryEntropyBase_two_one_sixteenth_le :
    Real.qaryEntropyBase 2 (1 / 16) ≤ 3 / 8 := by
  have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog1615 : Real.log (16 / 15 : ℝ) ≤ 1 / 15 :=
    (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hlog_inv : Real.log (15 / 16 : ℝ) = -Real.log (16 / 15 : ℝ) := by
    rw [← Real.log_inv]; norm_num
  have hlog_sixteenth : Real.logb 2 (1 / 16 : ℝ) = -4 := by
    rw [show (1 / 16 : ℝ) = (2 : ℝ) ^ (-4 : ℝ) by norm_num,
      Real.logb_rpow (by norm_num) (by norm_num)]
  have hlog_fifteen_sixteenths :
      Real.logb 2 (15 / 16 : ℝ) = -(Real.log (16 / 15 : ℝ) / Real.log 2) := by
    rw [Real.logb, hlog_inv, neg_div]
  rw [Real.qaryEntropyBase_eq_logb, show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num,
    show (1 : ℝ) - 1 / 16 = 15 / 16 by norm_num, Real.logb_one, mul_zero, zero_sub]
  simp only [Nat.cast_ofNat]
  rw [hlog_sixteenth, hlog_fifteen_sixteenths]
  have hdiv : Real.log (16 / 15 : ℝ) / Real.log 2 ≤ (1 / 15 : ℝ) / (1 / 2 : ℝ) :=
    div_le_div₀ (by norm_num) hlog1615 (by norm_num) hlog2_half.le
  linarith

private lemma hammingBallVolume_mono_radius {q n r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    hammingBallVolume q n r₁ ≤ hammingBallVolume q n r₂ := by
  rw [hammingBallVolume_eq_sum_hammingSphereVolume, hammingBallVolume_eq_sum_hammingSphereVolume]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hr))

/-- **MacWilliams–Sloane–Thompson Type II Gilbert–Varshamov bound**: for every `m ≥ 3` (block
length `n = 8 * m`), there exists a Type II binary linear code
`C : LinearCode (ZMod 2) (Fin (8 * m))` with `Module.finrank (ZMod 2) C = 4 * m`, every nonzero
codeword of weight at least `Nat.ceil ((8 * m : ℝ) / 16)`, and minimum Hamming distance at least
`Nat.ceil ((8 * m : ℝ) / 16)` (hence relative minimum distance at least `1 / 16`). -/
theorem exists_typeII_code_sixteenth {m : ℕ} (hm : 3 ≤ m) :
    ∃ C : LinearCode (ZMod 2) (Fin (8 * m)),
      BinaryCode.IsTypeII C ∧
      Module.finrank (ZMod 2) C = 4 * m ∧
      (∀ c ∈ C, c ≠ 0 → Nat.ceil ((8 * m : ℝ) / 16) ≤ hammingNorm c) ∧
      Nat.ceil ((8 * m : ℝ) / 16) ≤ (C : Set (Fin (8 * m) → ZMod 2)).hammingMinDist ∧
      (8 * m : ℝ) / 16 ≤ ((C : Set (Fin (8 * m) → ZMod 2)).hammingMinDist : ℝ) := by
  classical
  let ι := Fin (8 * m)
  let W : LinearCode (ZMod 2) ι := singleParityCheckCode (ZMod 2) ι
  have hW_even : BinaryCode.IsEven W :=
    BinaryCode.isEven_iff_le_singleParityCheckCode.mpr le_rfl
  have h1_mem : (1 : ι → ZMod 2) ∈ W := by
    rw [mem_singleParityCheckCode]
    simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff]
    exact ⟨4 * m, by simp [ι]; omega⟩
  have h1_ne : (⟨(1 : ι → ZMod 2), h1_mem⟩ : W) ≠ 0 := fun h0 ↦ by
    have := congrFun (congrArg Subtype.val h0) ⟨0, by omega⟩
    simp at this
  let R₁ : Submodule (ZMod 2) W := ZMod 2 ∙ ⟨(1 : ι → ZMod 2), h1_mem⟩
  have hR₁_dim : Module.finrank (ZMod 2) R₁ = 1 := finrank_span_singleton h1_ne
  let qW : QuadraticForm (ZMod 2) W :=
    { toFun := fun x ↦ ((hammingNorm x.val / 2 : ℕ) : ZMod 2)
      toFun_smul := fun a x ↦ by rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp
      exists_companion' :=
        ⟨LinearMap.mk₂ (ZMod 2)
          (fun x y ↦ x.val ⬝ᵥ y.val)
          (fun _ _ _ ↦ by simp [add_dotProduct])
          (fun _ _ _ ↦ by simp [smul_dotProduct])
          (fun _ _ _ ↦ by simp [dotProduct_add])
          (fun _ _ _ ↦ by simp [dotProduct_smul]),
        fun x y ↦ by
          simp only [Submodule.coe_add, LinearMap.mk₂_apply]
          rw [dotProduct_eq_card_support_inter]
          exact zmod2_half_add_eq (hammingNorm x.val) (hammingNorm y.val)
            (hammingNorm (x.val + y.val))
            (Finset.univ.filter fun i ↦ x.val i ≠ 0 ∧ y.val i ≠ 0).card
            (BinaryCode.isEven_iff.mp hW_even x.val x.property)
            (BinaryCode.isEven_iff.mp hW_even y.val y.property)
            (hammingNorm_add_add_two_mul_card_support_inter x.val y.val)⟩ }
  have hqW_polar : ∀ x y : W, QuadraticMap.polar qW x y = x.val ⬝ᵥ y.val := fun x y ↦ by
    simp only [QuadraticMap.polar, qW, QuadraticMap.coe_mk, Submodule.coe_add]
    have hadd := zmod2_half_add_eq (hammingNorm x.val) (hammingNorm y.val)
      (hammingNorm (x.val + y.val))
      (Finset.univ.filter fun i ↦ x.val i ≠ 0 ∧ y.val i ≠ 0).card
      (BinaryCode.isEven_iff.mp hW_even x.val x.property)
      (BinaryCode.isEven_iff.mp hW_even y.val y.property)
      (hammingNorm_add_add_two_mul_card_support_inter x.val y.val)
    rw [← dotProduct_eq_card_support_inter] at hadd
    rw [hadd]
    have hneg : ∀ z : ZMod 2, -z = z := fun z ↦ by revert z; decide
    rw [sub_eq_add_neg, sub_eq_add_neg, hneg, hneg, add_assoc]
    have h1 := zmod2_add_self ((hammingNorm x.val / 2 : ℕ) : ZMod 2)
    have h2 := zmod2_add_self ((hammingNorm y.val / 2 : ℕ) : ZMod 2)
    linear_combination h1 + h2
  have hR₁_rad : R₁ ≤ qW.radical := by
    intro x hx
    rw [QuadraticMap.mem_radical_iff']
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have hq1 : qW ⟨1, h1_mem⟩ = 0 := by
      change ((hammingNorm (1 : ι → ZMod 2) / 2 : ℕ) : ZMod 2) = 0
      have hwt1 : hammingNorm (1 : ι → ZMod 2) = 8 * m := by
        rw [show (1 : ι → ZMod 2) = Function.const ι (1 : ZMod 2) from rfl, hammingNorm_const]
        simp [ι]
      rw [hwt1, show 8 * m / 2 = 2 * (2 * m) by omega, ZMod.natCast_eq_zero_iff]
      exact dvd_mul_right 2 _
    refine ⟨by rw [qW.map_smul, hq1, smul_zero], fun y ↦ ?_⟩
    rw [QuadraticMap.map_add qW, qW.map_smul, hq1, smul_zero, zero_add,
      QuadraticMap.polar_smul_left, hqW_polar]
    have h1y : (1 : ι → ZMod 2) ⬝ᵥ y.val = 0 := by
      rw [dotProduct_comm, dotProduct_one_eq_hammingNorm, ZMod.natCast_eq_zero_iff_even]
      exact BinaryCode.isEven_iff.mp hW_even y.val y.property
    rw [h1y, smul_zero, add_zero]
  let V := W ⧸ R₁
  let Q : QuadraticForm (ZMod 2) V := qW.lift R₁ hR₁_rad
  have hW_dim : Module.finrank (ZMod 2) W = 8 * m - 1 := by
    have hcard : Nat.card W = 2 ^ (8 * m - 1) := by
      simp [W, ι]
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod] at hcard
    exact Nat.pow_right_injective (by decide : 1 < 2) hcard
  have hV_dim : Module.finrank (ZMod 2) V = 2 * (4 * m - 1) := by
    have h := Submodule.finrank_quotient_add_finrank R₁
    rw [hR₁_dim, hW_dim] at h
    change Module.finrank (ZMod 2) V + 1 = 8 * m - 1 at h
    omega
  have hB : Q.polarBilin.Nondegenerate := by
    rw [polarBilin_nondegenerate_iff_zmod2]
    intro z hz
    obtain ⟨x, rfl⟩ := R₁.mkQ_surjective z
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have hx_dual : x.val ∈ Submodule.euclideanDual (singleParityCheckCode (ZMod 2) ι) := by
      rw [Submodule.mem_euclideanDual']
      intro y hy
      have h0 := hz (R₁.mkQ ⟨y, hy⟩)
      change QuadraticMap.polar (qW.lift R₁ hR₁_rad)
        (Submodule.Quotient.mk x) (Submodule.Quotient.mk ⟨y, hy⟩) = 0 at h0
      rw [polar_lift_mk] at h0
      change QuadraticMap.polar qW x ⟨y, hy⟩ = 0 at h0
      rw [hqW_polar] at h0
      exact h0
    rw [euclideanDual_singleParityCheckCode, mem_repetitionCode] at hx_dual
    obtain ⟨a, ha⟩ := hx_dual
    rw [Submodule.mem_span_singleton]
    exact ⟨a, Subtype.ext (funext fun i ↦ by simp [← ha])⟩
  obtain ⟨C₀, hC₀_II, hC₀_dim⟩ := exists_typeII_code_mul_eight m (by omega)
  have hC₀_le_W : C₀ ≤ W :=
    BinaryCode.isEven_iff_le_singleParityCheckCode.mp hC₀_II.isDoublyEven.isEven
  have hR₁_le_C₀ : R₁ ≤ C₀.comap W.subtype := fun x hx ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact C₀.smul_mem c (BinaryCode.one_mem_of_isSelfDual hC₀_II.isSelfDual)
  let L : Submodule (ZMod 2) V := (C₀.comap W.subtype).map R₁.mkQ
  have hL_iso : Q.IsTotallyIsotropic L := by
    rw [QuadraticMap.isTotallyIsotropic_iff]
    rintro z ⟨x, hx, rfl⟩
    obtain ⟨k, hk⟩ := BinaryCode.isDoublyEven_iff.mp hC₀_II.isDoublyEven x.val hx
    change ((hammingNorm x.val / 2 : ℕ) : ZMod 2) = 0
    rw [hk, show 4 * k / 2 = 2 * k by omega, ZMod.natCast_eq_zero_iff]
    exact dvd_mul_right 2 k
  have hL_dim : Module.finrank (ZMod 2) L = 4 * m - 1 := by
    have h1 := finrank_map_mkQ_of_le hR₁_dim hR₁_le_C₀
    rw [finrank_comap_subtype_of_le hC₀_le_W, hC₀_dim] at h1
    have h1' : Module.finrank (ZMod 2) L + 1 = 4 * m := h1
    exact Nat.eq_sub_of_add_eq h1'
  set d : ℕ := Nat.ceil ((8 * m : ℝ) / 16)
  have hd_pos : 1 ≤ d := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by positivity))
  have hd_lt_8m : d < 8 * m := by
    have hle : (8 * m : ℝ) / 16 ≤ ((8 * m - 1 : ℕ) : ℝ) := by
      have hm_r : (3 : ℝ) ≤ m := by exact_mod_cast hm
      rw [Nat.cast_sub (by omega)]
      push_cast; linarith
    exact (Nat.ceil_le.mpr hle).trans_lt (by omega)
  let Bbad : Finset W :=
      Finset.univ.filter fun x : W ↦ 0 < hammingNorm x.val ∧ hammingNorm x.val < d
  let S : Finset V := Bbad.image R₁.mkQ
  have hS0 : ∀ v ∈ S, v ≠ 0 := by
    intro v hv h0
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    rw [Finset.mem_filter] at hx
    rw [R₁.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at h0
    obtain ⟨c, hc⟩ := h0
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · have hx0 : x.val = 0 := congrArg Subtype.val hc.symm
      rw [hx0, hammingNorm_zero] at hx; omega
    · have hx1 : x.val = 1 := by simpa using congrArg Subtype.val hc.symm
      have hwt1 : hammingNorm (1 : ι → ZMod 2) = 8 * m := by
        rw [show (1 : ι → ZMod 2) = Function.const ι (1 : ZMod 2) from rfl, hammingNorm_const]
        simp [ι]
      rw [hx1, hwt1] at hx; omega
  have hBbad_card : Bbad.card ≤ hammingBallVolume 2 (8 * m) (d - 1) := by
    have hsub : Bbad.image Subtype.val ⊆ hammingBall (0 : ι → ZMod 2) (d - 1) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_filter] at hx
      rw [mem_hammingBall, hammingDist_zero_left]; omega
    have hinj := (Finset.card_image_of_injective Bbad Subtype.val_injective).symm
    have hball := card_hammingBall (0 : ι → ZMod 2) (d - 1)
    simp only [ZMod.card, ι, Fintype.card_fin] at hball
    exact hinj ▸ (Finset.card_le_card hsub).trans_eq hball
  have hvol_le : hammingBallVolume 2 (8 * m) (d - 1) ≤ 2 ^ (3 * m) := by
    have hd_lt : ((d - 1 : ℕ) : ℝ) < (8 * m : ℝ) / 16 :=
      Nat.lt_ceil.mp (Nat.sub_lt hd_pos Nat.one_pos)
    have hd_floor : d - 1 ≤ ⌊(1 / 16 : ℝ) * (8 * m)⌋₊ := Nat.le_floor (by linarith)
    have h1 : (hammingBallVolume 2 (8 * m) (d - 1) : ℝ) ≤
        (hammingBallVolume 2 (8 * m) ⌊(1 / 16 : ℝ) * (8 * m)⌋₊ : ℝ) :=
      Nat.cast_le.mpr (hammingBallVolume_mono_radius hd_floor)
    have h2 : (hammingBallVolume 2 (8 * m) ⌊(1 / 16 : ℝ) * (8 * m)⌋₊ : ℝ) ≤
        (2 : ℝ) ^ (((8 * m : ℕ) : ℝ) * Real.qaryEntropyBase 2 (1 / 16)) := by
      simpa using hammingBallVolume_floor_le_rpow_qaryEntropyBase (q := 2) (n := 8 * m)
        (ρ := 1 / 16) (by decide) (by omega) ⟨by norm_num, by norm_num⟩
    have h3 : (2 : ℝ) ^ (((8 * m : ℕ) : ℝ) * Real.qaryEntropyBase 2 (1 / 16)) ≤
        (2 : ℝ) ^ (((8 * m : ℕ) : ℝ) * (3 / 8)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left qaryEntropyBase_two_one_sixteenth_le (Nat.cast_nonneg _))
    have h4 : (2 : ℝ) ^ (((8 * m : ℕ) : ℝ) * (3 / 8)) = ((2 ^ (3 * m) : ℕ) : ℝ) := by
      push_cast
      rw [← Real.rpow_natCast (2 : ℝ) (3 * m)]
      congr 1; push_cast; ring
    exact_mod_cast (h1.trans (h2.trans h3)).trans_eq h4
  have hScard : S.card < 2 ^ (Module.finrank (ZMod 2) L - 1) + 1 := by
    have hpow_lt : 2 ^ (3 * m) < 2 ^ (4 * m - 2) :=
      Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    have hS_le : S.card ≤ Bbad.card := Finset.card_image_le
    rw [hL_dim, show 4 * m - 1 - 1 = 4 * m - 2 by omega]
    omega
  obtain ⟨U, hU_iso, hU_dim, hU_avoid⟩ := exists_isTotallyIsotropic_disjoint_of_card_lt
    Q hB hL_iso (by rw [hL_dim, hV_dim]) (by omega) hS0 hScard
  let C : LinearCode (ZMod 2) ι := (U.comap R₁.mkQ).map W.subtype
  have hC_dim : Module.finrank (ZMod 2) C = 4 * m := by
    rw [Submodule.finrank_map_subtype_eq, finrank_comap_mkQ hR₁_dim U, hU_dim, hL_dim]
    omega
  have hC_de : BinaryCode.IsDoublyEven C := by
    rw [BinaryCode.isDoublyEven_iff]
    rintro c ⟨x, hx, rfl⟩
    have hxQ : Q (R₁.mkQ x) = 0 := hU_iso.apply_eq_zero hx
    change ((hammingNorm x.val / 2 : ℕ) : ZMod 2) = 0 at hxQ
    rw [ZMod.natCast_eq_zero_iff] at hxQ
    obtain ⟨k, hk⟩ := hxQ
    obtain ⟨p, hp⟩ := BinaryCode.isEven_iff.mp hW_even x.val x.property
    change 4 ∣ hammingNorm x.val
    omega
  have hC_sd : C.IsSelfDual :=
    Submodule.isSelfDual_iff_isSelfOrthogonal_and_two_mul_finrank_eq.mpr
      ⟨hC_de.isSelfOrthogonal, by rw [hC_dim, Fintype.card_fin]; omega⟩
  have hC_wt : ∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c := by
    rintro c ⟨x, hx, rfl⟩ hc0
    by_contra hlt
    push Not at hlt
    exact hU_avoid (R₁.mkQ x) (Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hammingNorm_pos_iff.mpr hc0, hlt⟩)) hx
  have hC_ne : C.toAddSubgroup ≠ ⊥ := fun hbot ↦ by
    have hC0 : C = ⊥ := Submodule.toAddSubgroup_injective hbot
    rw [hC0, finrank_bot] at hC_dim; omega
  have hC_dist : d ≤ (C : Set (Fin (8 * m) → ZMod 2)).hammingMinDist :=
    (Set.le_hammingMinDist_iff_hammingNorm hC_ne).mpr hC_wt
  exact ⟨C, hC_de.isTypeII hC_sd, hC_dim, hC_wt, hC_dist,
    (Nat.le_ceil ((8 * m : ℝ) / 16)).trans (Nat.cast_le.mpr hC_dist)⟩

/-- **Asymptotic Type II binary Gilbert–Varshamov family**: with block lengths `n i = 8 * (i + 3)`,
there exists a family of Type II binary linear codes `C i` of length `n i`, rate `1 / 2`, and
relative minimum distance at least `1 / 16` for every `i : ℕ`. -/
theorem exists_typeII_code_family_sixteenth :
    let n : ℕ → ℕ := fun i ↦ 8 * (i + 3)
    ∃ C : ∀ i : ℕ, LinearCode (ZMod 2) (Fin (n i)),
      ∀ i : ℕ,
        BinaryCode.IsTypeII (C i) ∧
        Module.finrank (ZMod 2) (C i) = 4 * (i + 3) ∧
        (Module.finrank (ZMod 2) (C i) : ℝ) / (n i : ℝ) = 1 / 2 ∧
        (1 / 16 : ℝ) ≤ ((C i : Set (Fin (n i) → ZMod 2)).hammingMinDist : ℝ) / (n i : ℝ) := by
  intro n
  have hex : ∀ i : ℕ, ∃ C : LinearCode (ZMod 2) (Fin (n i)),
      BinaryCode.IsTypeII C ∧
      Module.finrank (ZMod 2) C = 4 * (i + 3) ∧
      (8 * (i + 3) : ℝ) / 16 ≤ ((C : Set (Fin (n i) → ZMod 2)).hammingMinDist : ℝ) := by
    intro i
    obtain ⟨C, hII, hdim, _, _, hdist⟩ := exists_typeII_code_sixteenth (m := i + 3) (by omega)
    exact ⟨C, hII, hdim, by simpa [n] using hdist⟩
  refine ⟨fun i ↦ Classical.choose (hex i), fun i ↦ ?_⟩
  obtain ⟨hII, hdim, hdist⟩ := Classical.choose_spec (hex i)
  have hn_pos : (0 : ℝ) < (n i : ℝ) := by dsimp [n]; positivity
  refine ⟨hII, hdim, ?_, ?_⟩
  · dsimp [n] at hn_pos ⊢; rw [hdim]; push_cast; field_simp [hn_pos.ne']; ring
  · rw [le_div_iff₀ hn_pos]; dsimp [n] at hdist ⊢; push_cast; linarith

/-! ### Concrete $n = 8$ witness and $n = 4$ sharpness counterexample -/

/-- **Concrete `n = 8` Type II witness**: the `[8, 4, 4]` extended binary Hamming code generated
by `[I_4 | J_4 - I_4]` in `Fin 8 → ZMod 2` is Type II of dimension `4` and minimum Hamming
distance `4` (relative distance `1 / 2 ≥ 1 / 16`). -/
theorem typeII_gilbert_varshamov_witness_eight :
    let G : Matrix (Fin 4) (Fin 8) (ZMod 2) :=
      Matrix.of fun i j ↦
        if j.val < 4 then (if i.val = j.val then 1 else 0)
        else (if i.val + 4 = j.val then 0 else 1)
    let C : LinearCode (ZMod 2) (Fin 8) := G.generatedBy
    BinaryCode.IsTypeII C ∧
    Module.finrank (ZMod 2) C = 4 ∧
    (C : Set (Fin 8 → ZMod 2)).hammingMinDist = 4 ∧
    (∀ c ∈ C, c ≠ 0 → Nat.ceil ((8 : ℝ) / 16) ≤ hammingNorm c) ∧
    (8 : ℝ) / 16 ≤ ((C : Set (Fin 8 → ZMod 2)).hammingMinDist : ℝ) := by
  intro G C
  change BinaryCode.IsTypeII extendedHammingEightCode ∧
    Module.finrank (ZMod 2) extendedHammingEightCode = 4 ∧
    (extendedHammingEightCode : Set (Fin 8 → ZMod 2)).hammingMinDist = 4 ∧
    (∀ c ∈ extendedHammingEightCode, c ≠ 0 → Nat.ceil ((8 : ℝ) / 16) ≤ hammingNorm c) ∧
    (8 : ℝ) / 16 ≤ ((extendedHammingEightCode : Set (Fin 8 → ZMod 2)).hammingMinDist : ℝ)
  have hceil : Nat.ceil ((8 : ℝ) / 16) ≤ 4 := Nat.ceil_le.mpr (by norm_num)
  have hne : extendedHammingEightCode ≠ ⊥ := fun hbot ↦ by
    have h4 := finrank_extendedHammingEightCode
    rw [hbot, finrank_bot] at h4; omega
  have hadd : extendedHammingEightCode.toAddSubgroup ≠ ⊥ :=
    fun h ↦ hne (Submodule.toAddSubgroup_injective h)
  refine ⟨isTypeII_extendedHammingEightCode, finrank_extendedHammingEightCode,
    hammingMinDist_extendedHammingEightCode, fun c hc hc0 ↦ ?_, ?_⟩
  · have hd := (Set.le_hammingMinDist_iff_hammingNorm hadd).mp
      hammingMinDist_extendedHammingEightCode.ge c hc hc0
    exact hceil.trans hd
  · rw [hammingMinDist_extendedHammingEightCode]; norm_num

/-- **Sharpness counterexample at `n = 4`**: no Type II binary linear code exists at length `4`,
because every Type II binary code has length divisible by `8` (`IsTypeII.eight_dvd_card`). -/
theorem not_exists_typeII_code_four :
    ¬ ∃ C : LinearCode (ZMod 2) (Fin 4), BinaryCode.IsTypeII C := by
  rintro ⟨C, hC⟩
  have h8 : 8 ∣ Fintype.card (Fin 4) := hC.eight_dvd_card
  rw [Fintype.card_fin] at h8
  omega

end TypeIIGilbertVarshamov

end InformationTheory
