module

public import PaperLib.Combinatorics.Enumerative.IncidenceAlgebra.KazhdanLusztigStanley
public import PaperLib.RepresentationTheory.GeometricKazhdanLusztig.Subexpression
public import PaperLib.RepresentationTheory.HeckeAlgebra.ZeroHecke.Algebra

import TauCeti.GroupTheory.Coxeter.ChainProperty

/-!
# Bruhat Poset, Bruhat $R$-Polynomials, $P$-Kernels, and Kazhdan--Lusztig Polynomials

For any Coxeter system `cs : CoxeterSystem M W`, this module equips the Bruhat partial order on `W`
with unconditional local finiteness and `ℕ`/`ℤ` length gradings (`cs.BruhatPoset`), constructs
Soergel $R$-Laurent polynomials `cs.soergelRPoly`, classical Bruhat $R$-polynomials
`cs.bruhatRPoly`, and two-sided Stanley $P$-kernels `cs.signedBruhatPKernel` / `cs.bruhatPKernel`,
and derives Kazhdan--Lusztig polynomials `cs.klPoly` via Stanley's KLS theorem with strict
half-rank degree bounds, reflection identities, and constant-term normalization $P_{x, w}(0) = 1$.

## Main declarations

* `CoxeterSystem.bruhatIioFinset`, `CoxeterSystem.bruhatIccFinset`, `CoxeterSystem.BruhatPoset`,
  `CoxeterSystem.toBruhatPoset`: finite Bruhat ideals/intervals, local finiteness, covering
  relation, and `ℕ`/`ℤ` length gradings.
* `CoxeterSystem.soergelRPoly`, `CoxeterSystem.bruhatRPoly`, `CoxeterSystem.signedBruhatPKernel`,
  `CoxeterSystem.bruhatPKernel`: Soergel/Bruhat $R$-polynomials and two-sided Stanley $P$-kernels.
* `CoxeterSystem.klIncidence`, `CoxeterSystem.klPoly`: Kazhdan--Lusztig incidence function and
  polynomials via Stanley's KLS theorem, with degree bounds and $P_{x, w}(0) = 1$.
-/

public section

open CoxeterSystem Finset LaurentPolynomial PaperLib
open scoped Polynomial

namespace CoxeterSystem

/-! ### 1. Bruhat Poset, Unconditional Local Finiteness & Coxeter-Length Grading -/
section BruhatPoset
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
/-- Membership characterization for `PaperLib.CoxeterSystem.bruhatIicFinset cs`. -/
theorem mem_bruhatIicFinset_iff {x y : W} :
    x ∈ PaperLib.CoxeterSystem.bruhatIicFinset cs y ↔ cs.BruhatLE x y :=
  PaperLib.CoxeterSystem.mem_bruhatIicFinset cs

/-- Agreement between `PaperLib.CoxeterSystem.bruhatIicFinset cs y` and `cs.demazureBruhatFinset`
of a chosen reduced word for `y`. -/
theorem bruhatIicFinset_eq_demazureBruhatFinset (y : W) :
    PaperLib.CoxeterSystem.bruhatIicFinset cs y =
      cs.demazureBruhatFinset (cs.exists_isReduced y).choose := by
  obtain ⟨hr, hp⟩ := (cs.exists_isReduced y).choose_spec
  ext x
  rw [PaperLib.CoxeterSystem.mem_bruhatIicFinset cs, cs.mem_demazureBruhatFinset_iff,
    cs.demazureProd_eq_wordProd_of_isReduced hr, ← hp]

/-- Every principal lower Bruhat finset `PaperLib.CoxeterSystem.bruhatIicFinset cs y` has card
at most $2^{\ell(y)}$. -/
theorem card_bruhatIicFinset_le (y : W) :
    (PaperLib.CoxeterSystem.bruhatIicFinset cs y).card ≤ 2 ^ cs.length y := by
  classical
  have hs := (cs.exists_isReduced y).choose_spec
  rw [cs.bruhatIicFinset_eq_demazureBruhatFinset, cs.demazureBruhatFinset_def]
  exact Finset.card_image_le.trans (by simp [hs.1.eq.symm.trans (congrArg cs.length hs.2.symm)])

/-- Cardinality bound `Nat.card {x : W | cs.BruhatLE x y} ≤ 2 ^ cs.length y`. -/
theorem natCard_setOf_bruhatLE_le (y : W) :
    Nat.card {x : W | cs.BruhatLE x y} ≤ 2 ^ cs.length y := by
  rw [show {x : W | cs.BruhatLE x y} = (PaperLib.CoxeterSystem.bruhatIicFinset cs y : Set W) by
      ext; simp,
    Nat.card_coe_set_eq, Set.ncard_coe_finset]; exact cs.card_bruhatIicFinset_le y

@[instance_reducible]
private noncomputable def bruhatDecidableLE [DecidableEq W] : DecidableRel cs.BruhatLE :=
  fun x y ↦ decidable_of_iff (x ∈ PaperLib.CoxeterSystem.bruhatIicFinset cs y)
    cs.mem_bruhatIicFinset_iff

/-- Finite set of elements in the strict lower Bruhat ideal $\{x \in W \mid x < y\}$. -/
noncomputable def bruhatIioFinset (y : W) : Finset W := by
  classical exact (PaperLib.CoxeterSystem.bruhatIicFinset cs y).erase y

/-- Unfolding identity for `cs.bruhatIioFinset`. -/
lemma bruhatIioFinset_def [DecidableEq W] (y : W) :
    cs.bruhatIioFinset y = (PaperLib.CoxeterSystem.bruhatIicFinset cs y).erase y := by
  classical simp only [bruhatIioFinset]; ext z; simp

/-- Membership characterization for `cs.bruhatIioFinset`. -/
@[simp, grind =] theorem mem_bruhatIioFinset_iff {x y : W} :
    x ∈ cs.bruhatIioFinset y ↔ cs.BruhatLE x y ∧ x ≠ y := by
  classical simp [bruhatIioFinset, and_comm]

/-- Finite set of elements in the closed Bruhat interval $\{z \in W \mid x \le z \le y\}$. -/
noncomputable def bruhatIccFinset (x y : W) : Finset W :=
  let d : DecidablePred (cs.BruhatLE x) := @bruhatDecidableLE _ _ _ _ cs (Classical.decEq W) x
  @Finset.filter W (cs.BruhatLE x) d (PaperLib.CoxeterSystem.bruhatIicFinset cs y)

/-- Unfolding identity for `cs.bruhatIccFinset`. -/
lemma bruhatIccFinset_def [DecidableRel cs.BruhatLE] (x y : W) :
    cs.bruhatIccFinset x y =
      (PaperLib.CoxeterSystem.bruhatIicFinset cs y).filter (cs.BruhatLE x) := by
  ext z; simp [bruhatIccFinset]

/-- Membership characterization for `cs.bruhatIccFinset`. -/
@[simp, grind =] theorem mem_bruhatIccFinset_iff {x y z : W} :
    z ∈ cs.bruhatIccFinset x y ↔ cs.BruhatLE x z ∧ cs.BruhatLE z y := by
  simp [bruhatIccFinset, and_comm]

/-- The closed Bruhat interval $[x, x]$ is the singleton $\{x\}$. -/
@[simp, grind =] theorem bruhatIccFinset_self (x : W) : cs.bruhatIccFinset x x = {x} := by
  ext z; simp only [mem_bruhatIccFinset_iff, Finset.mem_singleton]
  exact ⟨fun ⟨h1, h2⟩ ↦ h2.antisymm h1, fun h ↦ h ▸ ⟨cs.bruhatLE_refl z, cs.bruhatLE_refl z⟩⟩

/-- The closed Bruhat interval $[x, y]$ is empty whenever $x \not\le y$. -/
theorem bruhatIccFinset_eq_empty_of_not_bruhatLE {x y : W} (h : ¬cs.BruhatLE x y) :
    cs.bruhatIccFinset x y = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun _ hz ↦
  h ((cs.mem_bruhatIccFinset_iff.mp hz).1.trans (cs.mem_bruhatIccFinset_iff.mp hz).2)

/-- The closed Bruhat interval $[1, y]$ equals the lower ideal
`PaperLib.CoxeterSystem.bruhatIicFinset cs y`. -/
@[simp, grind =] theorem bruhatIccFinset_one_left (y : W) :
    cs.bruhatIccFinset 1 y = PaperLib.CoxeterSystem.bruhatIicFinset cs y := by ext z; simp

/-- Wrapper equipping `W` with Bruhat order, `⊥ = 1`, local finiteness, and length gradings. -/
@[ext] structure BruhatPoset (cs : CoxeterSystem M W) where
  ofGroup :: /-- Underlying group element in `W`. -/ ofBruhatPoset : W

/-- Canonical bijection `W ≃ cs.BruhatPoset`. -/
def toBruhatPoset : W ≃ cs.BruhatPoset :=
  ⟨BruhatPoset.ofGroup, BruhatPoset.ofBruhatPoset, fun _ ↦ rfl, fun x ↦ by cases x; rfl⟩

/-- Unfolding identity for `cs.toBruhatPoset`. -/
lemma toBruhatPoset_def (w : W) : cs.toBruhatPoset w = BruhatPoset.ofGroup w := (rfl)

/-- Left inverse cancellation `(cs.toBruhatPoset w).ofBruhatPoset = w`. -/
@[simp, grind =] theorem ofBruhatPoset_toBruhatPoset (w : W) :
    (cs.toBruhatPoset w).ofBruhatPoset = w := (rfl)

/-- Right inverse cancellation `cs.toBruhatPoset x.ofBruhatPoset = x`. -/
@[simp, grind =] theorem toBruhatPoset_ofBruhatPoset (x : cs.BruhatPoset) :
    cs.toBruhatPoset x.ofBruhatPoset = x := by cases x; rfl

/-- Evaluation of `cs.toBruhatPoset.symm` as `BruhatPoset.ofBruhatPoset`. -/
@[simp, grind =] theorem toBruhatPoset_symm_apply (x : cs.BruhatPoset) :
    cs.toBruhatPoset.symm x = x.ofBruhatPoset := (rfl)

/-- `cs.BruhatPoset` inherits `[Nontrivial]` from `W`. -/
instance instNontrivialBruhatPoset [Nontrivial W] : Nontrivial cs.BruhatPoset :=
  Function.Injective.nontrivial (f := cs.toBruhatPoset) cs.toBruhatPoset.injective

/-- Decidable equality on `cs.BruhatPoset` induced from `W`. -/
instance instDecidableEqBruhatPoset [DecidableEq W] : DecidableEq cs.BruhatPoset :=
  fun a b ↦ decidable_of_iff (a.ofBruhatPoset = b.ofBruhatPoset) BruhatPoset.ext_iff.symm

/-- Bruhat partial order on `cs.BruhatPoset`. -/
instance instPartialOrderBruhatPoset : PartialOrder cs.BruhatPoset where
  le x y := cs.BruhatLE x.ofBruhatPoset y.ofBruhatPoset
  le_refl x := cs.bruhatLE_refl x.ofBruhatPoset; le_trans _ _ _ hxy hyz := hxy.trans hyz
  le_antisymm _ _ hxy hyx := BruhatPoset.ext (hxy.antisymm hyx)

/-- Order characterization on `cs.BruhatPoset` via `cs.BruhatLE`. -/
@[simp, grind =] theorem bruhatPoset_le_iff {x y : cs.BruhatPoset} :
    x ≤ y ↔ cs.BruhatLE x.ofBruhatPoset y.ofBruhatPoset := Iff.rfl

/-- Order characterization on images of `cs.toBruhatPoset`. -/
@[grind =] theorem toBruhatPoset_le_iff {x y : W} :
    cs.toBruhatPoset x ≤ cs.toBruhatPoset y ↔ cs.BruhatLE x y := Iff.rfl

/-- Strict order characterization on `cs.BruhatPoset`. -/
theorem bruhatPoset_lt_iff {x y : cs.BruhatPoset} :
    x < y ↔ cs.BruhatLE x.ofBruhatPoset y.ofBruhatPoset ∧ x.ofBruhatPoset ≠ y.ofBruhatPoset := by
  rw [lt_iff_le_and_ne, bruhatPoset_le_iff, ne_eq, BruhatPoset.ext_iff]

/-- Strict order characterization on images of `cs.toBruhatPoset`. -/
@[simp, grind =] theorem toBruhatPoset_lt_iff {x y : W} :
    cs.toBruhatPoset x < cs.toBruhatPoset y ↔ cs.BruhatLE x y ∧ x ≠ y := cs.bruhatPoset_lt_iff

/-- `1 : W` is the minimum element of `cs.BruhatPoset`. -/
instance instOrderBotBruhatPoset : OrderBot cs.BruhatPoset where
  bot := cs.toBruhatPoset 1; bot_le _ := cs.bruhatPoset_le_iff.mpr (by simp [cs.one_bruhatLE])

/-- The underlying group element of `⊥ : cs.BruhatPoset` is `1`. -/
@[simp, grind =] theorem ofBruhatPoset_bot : (⊥ : cs.BruhatPoset).ofBruhatPoset = 1 := (rfl)

/-- `cs.toBruhatPoset` sends `1 : W` to `⊥ : cs.BruhatPoset`. -/
@[simp, grind =] theorem toBruhatPoset_one : cs.toBruhatPoset 1 = ⊥ := (rfl)

/-- Unconditional local finiteness of `cs.BruhatPoset` for any Coxeter system `cs`. -/
noncomputable instance instLocallyFiniteOrderBruhatPoset : LocallyFiniteOrder cs.BruhatPoset :=
  @LocallyFiniteOrder.ofIcc _ _ (Classical.decEq _)
    (fun a b ↦ (cs.bruhatIccFinset a.ofBruhatPoset b.ofBruhatPoset).map
      cs.toBruhatPoset.toEmbedding) fun _ _ _ ↦ by simp [Finset.mem_map_equiv]

/-- Unconditional finiteness of lower ideals in `cs.BruhatPoset`. -/
noncomputable instance instLocallyFiniteOrderBotBruhatPoset :
    LocallyFiniteOrderBot cs.BruhatPoset :=
  @LocallyFiniteOrderBot.ofIic _ _ (Classical.decEq _)
    (fun a ↦ (PaperLib.CoxeterSystem.bruhatIicFinset cs a.ofBruhatPoset).map
      cs.toBruhatPoset.toEmbedding)
    fun _ _ ↦ by simp [Finset.mem_map_equiv]

/-- Closed interval `Finset.Icc` in `cs.BruhatPoset` as the image of `cs.bruhatIccFinset`. -/
theorem Icc_toBruhatPoset (x y : W) : Finset.Icc (cs.toBruhatPoset x) (cs.toBruhatPoset y) =
    (cs.bruhatIccFinset x y).map cs.toBruhatPoset.toEmbedding := (rfl)

/-- Principal lower ideal `Finset.Iic` in `cs.BruhatPoset` as the image of
`PaperLib.CoxeterSystem.bruhatIicFinset cs`. -/
theorem Iic_toBruhatPoset (y : W) : Finset.Iic (cs.toBruhatPoset y) =
    (PaperLib.CoxeterSystem.bruhatIicFinset cs y).map cs.toBruhatPoset.toEmbedding := (rfl)

/-- Covering characterization $x \lessdot y \iff x \le y \wedge \ell(x) + 1 = \ell(y)$. -/
theorem bruhatPoset_covBy_iff {x y : cs.BruhatPoset} :
    x ⋖ y ↔ x ≤ y ∧ cs.length x.ofBruhatPoset + 1 = cs.length y.ofBruhatPoset := by
  refine ⟨fun h ↦ ⟨h.le, ?_⟩, fun ⟨hle, hlen⟩ ↦ ⟨?_, fun z hxz hzy ↦ ?_⟩⟩
  · have hlt := cs.bruhatPoset_lt_iff.mp h.lt
    obtain ⟨z, hxz, hzy, hzlen⟩ := hlt.1.exists_bruhatStep_of_ne hlt.2
    obtain rfl | hlt_xz := (cs.bruhatPoset_le_iff.mpr hxz : x ≤ cs.toBruhatPoset z).eq_or_lt
    · exact hzlen
    · exact absurd (h.2 hlt_xz (cs.bruhatPoset_lt_iff.mpr ⟨hzy.bruhatLE, fun heq ↦ by
        rw [ofBruhatPoset_toBruhatPoset] at heq; rw [heq] at hzlen; omega⟩)) (by simp)
  · exact cs.bruhatPoset_lt_iff.mpr ⟨hle, fun heq ↦ by rw [heq] at hlen; omega⟩
  · have h1 := cs.bruhatPoset_lt_iff.mp hxz; have h2 := cs.bruhatPoset_lt_iff.mp hzy
    have hl1 := h1.1.length_lt_of_ne h1.2; have hl2 := h2.1.length_lt_of_ne h2.2; omega

/-- `ℕ`-grading of `cs.BruhatPoset` by Coxeter length, with minimum grade `0` at `⊥ = 1`. -/
noncomputable instance instGradeMinOrderNatBruhatPoset : GradeMinOrder ℕ cs.BruhatPoset where
  grade x := cs.length x.ofBruhatPoset
  grade_strictMono _ _ hxy := let h := cs.bruhatPoset_lt_iff.mp hxy; h.1.length_lt_of_ne h.2
  covBy_grade _ _ hcov := Order.covBy_iff_add_one_eq.mpr (cs.bruhatPoset_covBy_iff.mp hcov).2
  isMin_grade x hx := by rw [hx.eq_bot, ofBruhatPoset_bot, cs.length_one]; exact isMin_bot

/-- `ℕ`-grade of an element of `cs.BruhatPoset` is its Coxeter length. -/
@[simp, grind =] theorem grade_nat_bruhatPoset (x : cs.BruhatPoset) :
    grade ℕ x = cs.length x.ofBruhatPoset := (rfl)

/-- `ℤ`-grade of an element of `cs.BruhatPoset` is its integer-cast Coxeter length. -/
@[simp, grind =] theorem grade_int_bruhatPoset (x : cs.BruhatPoset) :
    grade ℤ x = (cs.length x.ofBruhatPoset : ℤ) := (rfl)

/-- Relative rank in `cs.BruhatPoset` equals $\ell(y) - \ell(x)$. -/
@[simp, grind =] theorem relRank_bruhatPoset (x y : cs.BruhatPoset) :
    IncidenceAlgebra.relRank x y = cs.length y.ofBruhatPoset - cs.length x.ofBruhatPoset := by
  rw [IncidenceAlgebra.relRank_def, grade_int_bruhatPoset, grade_int_bruhatPoset]; omega

/-- Relative rank of `cs.toBruhatPoset` images equals $\ell(y) - \ell(x)$. -/
@[grind =] theorem relRank_toBruhatPoset (x y : W) : IncidenceAlgebra.relRank (cs.toBruhatPoset x)
    (cs.toBruhatPoset y) = cs.length y - cs.length x := cs.relRank_bruhatPoset _ _
end BruhatPoset

/-! ### 2. Soergel $R$-Laurent Polynomials, Classical Bruhat $R$-Polynomials & Bruhat $P$-Kernels -/
section BruhatRPoly
open CoxeterMatrix.HeckeAlgebra (SoergelHeckeAlgebra soergelParam soergelParam_def basisTw
  coe_basisTw Tw Tw_one T_mul_Tw_of_not_isLeftDescent basisTw_repr_T_mul klHeckeBar klHeckeBar_T
  klHeckeBar_smul klHeckeBar_klHeckeBar)
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
private lemma basis_repr_sum {R ι A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    [DecidableEq ι] (b : Module.Basis ι R A) (s : Finset ι) (c : ι → R) (x : ι) :
    b.repr (∑ z ∈ s, c z • b z) x = if x ∈ s then c x else 0 := by
  rw [map_sum, sum_apply]
  simp_rw [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_apply]; simp

private lemma basis_sum_eq {R ι A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    (b : Module.Basis ι R A) (h : A) (s : Finset ι) (hs : ∀ z, b.repr h z ≠ 0 → z ∈ s) :
    h = ∑ z ∈ s, b.repr h z • b z := by
  classical
  refine b.repr.injective (Finsupp.ext fun u ↦ ?_); rw [basis_repr_sum]; split_ifs with hu; · rfl
  · exact not_imp_comm.mp (hs u) hu

private lemma coeff_T_mul (S : Type*) [CommRing S] (m : ℤ) (f : LaurentPolynomial S) (k : ℤ) :
    (T m * f).coeff k = f.coeff (k - m) := by
  rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_add_eq_sub]

private lemma mapRingHom_laurentT {S S' : Type*} [CommRing S] [CommRing S'] (φ : S →+* S')
    (n : ℤ) : AddMonoidAlgebra.mapRingHom ℤ φ (T n) = T n := by
  rw [LaurentPolynomial.T, LaurentPolynomial.T, AddMonoidAlgebra.mapRingHom_single, map_one]

private lemma exists_simple_mul_of_length_eq_succ {y : W} {n : ℕ} (hn : cs.length y = n + 1) :
    ∃ i u, y = cs.simple i * u ∧ cs.length u = n ∧ ¬cs.IsLeftDescent u i ∧
      cs.IsLeftDescent y i := by
  obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one (w := y) (fun h ↦ by subst h; simp at hn)
  refine ⟨i, cs.simple i * y, by rw [cs.simple_mul_simple_cancel_left], ?_,
    cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hi, hi⟩
  have hlen := cs.isLeftDescent_iff.mp hi; omega

/-- Soergel $R$-Laurent polynomial $r_{x, y}(v) := [H_x](\overline{H_y}) \in S[v, v^{-1}]$. -/
noncomputable def soergelRPoly (S : Type*) [CommRing S] (x y : W) : LaurentPolynomial S :=
  (basisTw (soergelParam S) cs).repr (klHeckeBar M S (Tw (soergelParam S) cs y)) x

/-- Unfolding identity for `cs.soergelRPoly`. -/
lemma soergelRPoly_def (S : Type*) [CommRing S] (x y : W) : cs.soergelRPoly S x y =
    (basisTw (soergelParam S) cs).repr (klHeckeBar M S (Tw (soergelParam S) cs y)) x := (rfl)

/-- Evaluation of `cs.soergelRPoly` at $y = 1$: $r_{x, 1}(v) = \delta_{x, 1}$. -/
theorem soergelRPoly_one_right (S : Type*) [CommRing S] [DecidableEq W] (x : W) :
    cs.soergelRPoly S x 1 = if x = 1 then 1 else 0 := by
  rw [soergelRPoly_def, Tw_one, map_one, ← Tw_one (soergelParam S) cs, ← coe_basisTw,
    Module.Basis.repr_self]
  by_cases hx : x = 1 <;> simp [hx]

/-- Normalization $r_{1, 1}(v) = 1$. -/
@[grind =] theorem soergelRPoly_one_one (S : Type*) [CommRing S] :
    cs.soergelRPoly S 1 1 = 1 := by classical simp [cs.soergelRPoly_one_right]

/-- Simple-reflection left recurrence for `cs.soergelRPoly` when `¬cs.IsLeftDescent u i`. -/
theorem soergelRPoly_simple_mul (S : Type*) [CommRing S] {i : B} {u : W}
    (hu : ¬cs.IsLeftDescent u i) (x : W) :
    cs.soergelRPoly S x (cs.simple i * u) = cs.soergelRPoly S (cs.simple i * x) u +
      if cs.IsLeftDescent x i then 0 else (T 1 - T (-1)) * cs.soergelRPoly S x u := by
  rw [soergelRPoly_def, ← T_mul_Tw_of_not_isLeftDescent hu, map_mul, klHeckeBar_T, add_mul,
    ← Algebra.smul_def, map_add, add_apply, basisTw_repr_T_mul, map_smul,
    smul_apply, smul_eq_mul, soergelRPoly_def, soergelRPoly_def]
  split_ifs with hx; · simp only [soergelParam_def, add_zero]; ring
  · simp only [zero_add]

/-- Functorial base-change compatibility of `cs.soergelRPoly` along `φ : S →+* S'`. -/
@[simp, grind =] theorem mapRingHom_soergelRPoly {S S' : Type*} [CommRing S] [CommRing S']
    (φ : S →+* S') (x y : W) :
    AddMonoidAlgebra.mapRingHom ℤ φ (cs.soergelRPoly S x y) = cs.soergelRPoly S' x y := by
  induction hn : cs.length y generalizing x y with
  | zero => obtain rfl := cs.length_eq_zero_iff.mp hn; classical
            rw [cs.soergelRPoly_one_right, cs.soergelRPoly_one_right]; split_ifs <;> simp
  | succ n ih =>
    obtain ⟨i, u, rfl, hu_len, hu_nd, -⟩ := cs.exists_simple_mul_of_length_eq_succ hn
    rw [cs.soergelRPoly_simple_mul S hu_nd x, cs.soergelRPoly_simple_mul S' hu_nd x,
      map_add, ih (cs.simple i * x) u hu_len]; congr 1; split_ifs; · simp
    · rw [map_mul, map_sub, ih x u hu_len, mapRingHom_laurentT, mapRingHom_laurentT]

/-- Support vanishing $r_{x, y}(v) = 0$ whenever $x \not\le y$. -/
theorem soergelRPoly_eq_zero_of_not_bruhatLE (S : Type*) [CommRing S] {x y : W}
    (hxy : ¬cs.BruhatLE x y) : cs.soergelRPoly S x y = 0 := by
  induction hn : cs.length y generalizing x y with
  | zero => obtain rfl := cs.length_eq_zero_iff.mp hn; classical
            simp [cs.soergelRPoly_one_right, show x ≠ 1 from fun h ↦ hxy (h ▸ cs.bruhatLE_refl 1)]
  | succ n ih =>
    obtain ⟨i, u, rfl, hu_len, hu_nd, -⟩ := cs.exists_simple_mul_of_length_eq_succ hn
    have hu_le : cs.BruhatLE u (cs.simple i * u) := (cs.bruhatLE_refl u).bruhatLE_simple_mul hu_nd
    rw [cs.soergelRPoly_simple_mul S hu_nd x]; split_ifs with hx
    · rw [add_zero]; exact ih (fun hle ↦ hxy <| by
        simpa [cs.simple_mul_simple_cancel_left] using hle.simple_mul_of_not_isLeftDescent i hu_nd)
        hu_len
    · have hsx := (cs.bruhatLE_refl x).bruhatLE_simple_mul hx
      rw [ih (fun hle ↦ hxy (hsx.trans (hle.trans hu_le))) hu_len,
        ih (fun hle ↦ hxy (hle.trans hu_le)) hu_len, mul_zero, add_zero]

/-- Diagonal normalization $r_{y, y}(v) = 1$. -/
@[simp, grind =] theorem soergelRPoly_self (S : Type*) [CommRing S] (y : W) :
    cs.soergelRPoly S y y = 1 := by
  induction hn : cs.length y generalizing y with
  | zero => obtain rfl := cs.length_eq_zero_iff.mp hn; exact cs.soergelRPoly_one_one S
  | succ n ih =>
    obtain ⟨i, u, rfl, hu_len, hu_nd, hi⟩ := cs.exists_simple_mul_of_length_eq_succ hn
    rw [cs.soergelRPoly_simple_mul S hu_nd, ite_eq_left hi, add_zero,
      cs.simple_mul_simple_cancel_left]; exact ih u hu_len

/-- Expansion of `[H_x](\overline{h})` in terms of `cs.soergelRPoly` over a support finset `s`. -/
theorem basisTw_repr_klHeckeBar (S : Type*) [CommRing S] (h : SoergelHeckeAlgebra M S)
    (s : Finset W) (hs : ∀ z, (basisTw (soergelParam S) cs).repr h z ≠ 0 → z ∈ s) (x : W) :
    (basisTw (soergelParam S) cs).repr (klHeckeBar M S h) x =
      ∑ z ∈ s, invert ((basisTw (soergelParam S) cs).repr h z) * cs.soergelRPoly S x z := by
  conv_lhs => rw [basis_sum_eq (basisTw (soergelParam S) cs) h s hs]
  rw [map_sum]; simp_rw [coe_basisTw, klHeckeBar_smul, map_sum, map_smul, sum_apply,
    smul_apply, smul_eq_mul, soergelRPoly_def]

/-- Bar-involution orthogonality $\sum_{x \le z \le y} r_{x, z}(v) \overline{r_{z, y}(v)} =
\delta_{x, y}$. -/
theorem sum_soergelRPoly_mul_invert (S : Type*) [CommRing S] [DecidableEq W] (x y : W) :
    ∑ z ∈ cs.bruhatIccFinset x y, cs.soergelRPoly S x z * invert (cs.soergelRPoly S z y) =
      if x = y then 1 else 0 := by
  have hinv := cs.basisTw_repr_klHeckeBar S (klHeckeBar M S (Tw (soergelParam S) cs y))
    (PaperLib.CoxeterSystem.bruhatIicFinset cs y) (fun z hz ↦ cs.mem_bruhatIicFinset_iff.mpr
      (not_imp_comm.mp (cs.soergelRPoly_eq_zero_of_not_bruhatLE S) hz)) x
  rw [klHeckeBar_klHeckeBar, ← coe_basisTw, Module.Basis.repr_self] at hinv
  simp_rw [coe_basisTw, ← soergelRPoly_def] at hinv
  rw [(Finset.sum_subset (fun z hz ↦ cs.mem_bruhatIicFinset_iff.mpr
      (cs.mem_bruhatIccFinset_iff.mp hz).2) fun z hzy hnot ↦ by
      rw [cs.soergelRPoly_eq_zero_of_not_bruhatLE S (fun hxz ↦ hnot (cs.mem_bruhatIccFinset_iff.mpr
        ⟨hxz, cs.mem_bruhatIicFinset_iff.mp hzy⟩)), zero_mul]).trans
    (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _), ← hinv, Finsupp.single_apply]

private lemma soergelRPoly_structure (S : Type*) [CommRing S] {x y : W} (hxy : cs.BruhatLE x y) :
    let d := cs.length y - cs.length x
    (∀ k : ℤ, (|k| > (d : ℤ) ∨ ¬(k ≡ (d : ℤ) [ZMOD 2])) → (cs.soergelRPoly S x y).coeff k = 0) ∧
    (cs.soergelRPoly S x y).coeff (-(d : ℤ)) = (-1 : S) ^ d ∧
    invert (cs.soergelRPoly S x y) = (-1 : ℤ) ^ d • cs.soergelRPoly S x y := by
  induction hn : cs.length y generalizing x y with
  | zero =>
    obtain rfl := cs.length_eq_zero_iff.mp hn; obtain rfl := cs.bruhatLE_one_iff.mp hxy
    simp only [cs.length_one, Nat.sub_self, Nat.cast_zero, neg_zero, pow_zero, one_smul,
      cs.soergelRPoly_self, map_one, and_true]
    refine ⟨fun k hk ↦ ?_, by rw [← map_one C, C_apply]; simp⟩
    rw [← map_one C, C_apply, ite_eq_right (by rintro rfl; simp [Int.ModEq] at hk)]
  | succ n ih =>
    obtain ⟨i, u, rfl, hu_len, hu_nd, hi⟩ := cs.exists_simple_mul_of_length_eq_succ hn
    by_cases hx : cs.IsLeftDescent x i
    · have hsx_le : cs.BruhatLE (cs.simple i * x) u := by
        simpa [cs.simple_mul_simple_cancel_left] using hxy.simple_mul_simple_mul_of_isLeftDescent hx
      have hx_len := cs.isLeftDescent_iff.mp hx; obtain ⟨hsupp, hlow, hbar⟩ := ih hsx_le hu_len
      dsimp only; rw [cs.soergelRPoly_simple_mul S hu_nd, ite_eq_left hx, add_zero,
        show n + 1 - cs.length x = n - cs.length (cs.simple i * x) by omega]
      exact ⟨hsupp, hlow, hbar⟩
    · have hsx_len := cs.not_isLeftDescent_iff.mp hx
      have hrec : cs.soergelRPoly S x (cs.simple i * u) =
          cs.soergelRPoly S (cs.simple i * x) u + (T 1 - T (-1)) * cs.soergelRPoly S x u := by
        rw [cs.soergelRPoly_simple_mul S hu_nd, ite_eq_right hx]
      have hsx_d : cs.IsLeftDescent (cs.simple i * x) i :=
        cs.isLeftDescent_iff.mpr (by rw [cs.simple_mul_simple_cancel_left]; omega)
      have hxu : cs.BruhatLE x u := by simpa [cs.simple_mul_simple_cancel_left] using
        (hxy.simple_mul_of_isLeftDescent i hi).simple_mul_simple_mul_of_isLeftDescent hsx_d
      have hlen_x : cs.length x ≤ n := hu_len ▸ hxu.length_le; dsimp only
      set d := n + 1 - cs.length x; have hd_eq : d = (n - cs.length x) + 1 := by omega
      obtain ⟨hsupp2, hlow2, hbar2⟩ := ih hxu hu_len
      have hshift (k : ℤ) : ((T 1 - T (-1)) * cs.soergelRPoly S x u).coeff k =
          (cs.soergelRPoly S x u).coeff (k - 1) - (cs.soergelRPoly S x u).coeff (k + 1) := by
        rw [sub_mul, AddMonoidAlgebra.coeff_sub, sub_apply, coeff_T_mul, coeff_T_mul,
          sub_neg_eq_add]
      obtain ⟨hs1, hlow1, hb1⟩ : (∀ k : ℤ, (|k| > (d : ℤ) ∨ ¬(k ≡ (d : ℤ) [ZMOD 2])) →
            (cs.soergelRPoly S (cs.simple i * x) u).coeff k = 0) ∧
          (cs.soergelRPoly S (cs.simple i * x) u).coeff (-(d : ℤ)) = 0 ∧
          invert (cs.soergelRPoly S (cs.simple i * x) u) =
            (-1 : ℤ) ^ d • cs.soergelRPoly S (cs.simple i * x) u := by
        by_cases hsx_u : cs.BruhatLE (cs.simple i * x) u
        · obtain ⟨hs1, _, hb1⟩ := ih hsx_u hu_len
          have hlen_sx := hsx_u.length_le
          have hd : d = (n - cs.length (cs.simple i * x)) + 2 := by omega
          refine ⟨fun k hk ↦ hs1 k (hk.elim (fun _ ↦ .inl (by omega)) fun hp ↦ .inr fun hm ↦ hp ?_),
            hs1 (-(d : ℤ)) (.inl (by rw [gt_iff_lt, lt_abs]; right; omega)),
            by rw [hb1, hd, pow_add, sq, neg_one_mul, neg_neg, mul_one]⟩
          rw [hd, Nat.cast_add, Nat.cast_ofNat]
          exact hm.trans (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩)
        · rw [cs.soergelRPoly_eq_zero_of_not_bruhatLE S hsx_u, map_zero, smul_zero]
          exact ⟨fun _ _ ↦ rfl, rfl, rfl⟩
      refine ⟨fun k hk ↦ ?_, ?_, ?_⟩
      · rw [hrec, AddMonoidAlgebra.coeff_add, add_apply, hs1 k hk, zero_add, hshift,
          hsupp2 (k - 1) (hk.elim (fun habs ↦ .inl (by rw [gt_iff_lt, lt_abs] at habs ⊢; omega))
            fun hpar ↦ .inr fun hm ↦ hpar
              (by rw [hd_eq, Nat.cast_add, Nat.cast_one]; simpa using hm.add_right 1)),
          hsupp2 (k + 1) (hk.elim (fun habs ↦ .inl (by rw [gt_iff_lt, lt_abs] at habs ⊢; omega))
            fun hpar ↦ .inr fun hm ↦ hpar (by rw [hd_eq, Nat.cast_add, Nat.cast_one]; simpa
              [Int.ModEq] using (hm.sub_right 1).trans (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩))),
          sub_self]
      · rw [hrec, AddMonoidAlgebra.coeff_add, add_apply, hlow1, zero_add, hshift,
          hsupp2 (-(d : ℤ) - 1) (.inl (by rw [gt_iff_lt, lt_abs]; right; omega)), zero_sub,
          show -(d : ℤ) + 1 = -((n - cs.length x : ℕ) : ℤ) by omega, hlow2, hd_eq, pow_succ,
          mul_neg_one]
      · rw [hrec, map_add, map_mul, map_sub, invert_T, invert_T, hb1, hbar2, smul_add, hd_eq,
          pow_succ, mul_neg_one, neg_smul, neg_smul, mul_smul_comm]
        congr 1; rw [← smul_neg]; congr 1; rw [neg_neg, ← neg_mul, neg_sub]

/-- Bar-inversion sign identity $\overline{r_{x, y}(v)} = (-1)^{\ell(y) - \ell(x)} r_{x, y}(v)$. -/
theorem invert_soergelRPoly (S : Type*) [CommRing S] {x y : W} (hxy : cs.BruhatLE x y) :
    invert (cs.soergelRPoly S x y) =
      (-1 : ℤ) ^ (cs.length y - cs.length x) • cs.soergelRPoly S x y :=
  (cs.soergelRPoly_structure S hxy).2.2

/-- Classical Bruhat $R$-polynomial $R_{x, y}(q) \in \mathbb{Z}[q]$ ($0$ for $x \not\le y$). -/
noncomputable def bruhatRPoly (x y : W) : ℤ[X] :=
  if @Decidable.decide (cs.BruhatLE x y) (Classical.propDecidable _) then
    let d := cs.length y - cs.length x; ∑ k ∈ Finset.range (d + 1),
      Polynomial.monomial k ((cs.soergelRPoly ℤ x y).coeff (2 * (k : ℤ) - (d : ℤ)))
  else 0

/-- Unfolding identity for `cs.bruhatRPoly`. -/
lemma bruhatRPoly_def [DecidableRel cs.BruhatLE] (x y : W) :
    cs.bruhatRPoly x y = if cs.BruhatLE x y then
      ∑ k ∈ Finset.range (cs.length y - cs.length x + 1), Polynomial.monomial k
        ((cs.soergelRPoly ℤ x y).coeff (2 * (k : ℤ) - (cs.length y - cs.length x : ℕ)))
    else 0 := by simp only [bruhatRPoly, decide_eq_true_iff]

/-- Support vanishing $R_{x, y}(q) = 0$ whenever $x \not\le y$. -/
theorem bruhatRPoly_eq_zero_of_not_bruhatLE {x y : W} (hxy : ¬cs.BruhatLE x y) :
    cs.bruhatRPoly x y = 0 := by classical rw [cs.bruhatRPoly_def, ite_eq_right hxy]

/-- Coefficient extraction $[q^k](R_{x, y})$ in terms of `cs.soergelRPoly ℤ x y` for $x \le y$. -/
theorem coeff_bruhatRPoly_of_bruhatLE {x y : W} (hxy : cs.BruhatLE x y) (k : ℕ) :
    (cs.bruhatRPoly x y).coeff k =
      (cs.soergelRPoly ℤ x y).coeff (2 * (k : ℤ) - ((cs.length y - cs.length x : ℕ) : ℤ)) := by
  classical
  set d := cs.length y - cs.length x with hd
  rw [cs.bruhatRPoly_def, ite_eq_left hxy, Polynomial.finsetSum_coeff, ← hd]; by_cases hk : k ≤ d
  · rw [Finset.sum_eq_single k (fun m _ hmk ↦ by simp [Polynomial.coeff_monomial, hmk])
      (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot)]; simp
  · rw [Finset.sum_eq_zero fun m hm ↦ by have hml := Finset.mem_range.mp hm; simp
      [Polynomial.coeff_monomial, show m ≠ k by omega]]
    exact ((cs.soergelRPoly_structure ℤ hxy).1 _
      (.inl (by rw [← hd, gt_iff_lt, lt_abs]; left; omega))).symm

/-- Diagonal normalization $R_{y, y}(q) = 1$. -/
@[simp, grind =] theorem bruhatRPoly_self (y : W) : cs.bruhatRPoly y y = 1 := by
  classical rw [cs.bruhatRPoly_def, ite_eq_left (cs.bruhatLE_refl y)]; simp

/-- Degree bound $\deg R_{x, y} \le \ell(y) - \ell(x)$. -/
theorem natDegree_bruhatRPoly_le (x y : W) :
    (cs.bruhatRPoly x y).natDegree ≤ cs.length y - cs.length x := by
  by_cases hxy : cs.BruhatLE x y
  · set d := cs.length y - cs.length x with hd
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro k hk
    rw [cs.coeff_bruhatRPoly_of_bruhatLE hxy k]; exact (cs.soergelRPoly_structure ℤ hxy).1 _
      (.inl (by rw [← hd, gt_iff_lt, lt_abs]; left; omega))
  · rw [cs.bruhatRPoly_eq_zero_of_not_bruhatLE hxy, Polynomial.natDegree_zero]; exact Nat.zero_le _

/-- Constant-term coefficient $[q^0](R_{x, y}) = (-1)^{\ell(y) - \ell(x)}$ for $x \le y$. -/
theorem coeff_zero_bruhatRPoly {x y : W} (hxy : cs.BruhatLE x y) :
    (cs.bruhatRPoly x y).coeff 0 = (-1 : ℤ) ^ (cs.length y - cs.length x) := by
  rw [cs.coeff_bruhatRPoly_of_bruhatLE hxy 0, Nat.cast_zero, mul_zero, zero_sub]
  exact (cs.soergelRPoly_structure ℤ hxy).2.1

/-- Constant-term evaluation $R_{x, y}(0) = (-1)^{\ell(y) - \ell(x)}$ for $x \le y$. -/
theorem eval_zero_bruhatRPoly {x y : W} (hxy : cs.BruhatLE x y) :
    (cs.bruhatRPoly x y).eval 0 = (-1 : ℤ) ^ (cs.length y - cs.length x) := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, cs.coeff_zero_bruhatRPoly hxy]

private lemma coeff_eval₂_T_two (S : Type*) [CommRing S] (P : ℤ[X]) (m : ℤ) :
    (Polynomial.eval₂ (C.comp (Int.castRingHom S)) (T 2 : LaurentPolynomial S) P).coeff m =
      if 0 ≤ m ∧ 2 ∣ m then (P.coeff (m / 2).toNat : S) else 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval₂_add, AddMonoidAlgebra.coeff_add,
      add_apply, hp, hq]; split_ifs <;> simp
  | monomial k a =>
    simp only [Polynomial.eval₂_monomial, RingHom.comp_apply, Int.coe_castRingHom, T_pow,
      ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      Polynomial.coeff_monomial]
    by_cases hm : m = (k : ℤ) * 2
    · rw [ite_eq_left hm, ite_eq_left ⟨by omega, ⟨k, by omega⟩⟩, ite_eq_left (by omega)]
    · rw [ite_eq_right hm]; by_cases hc : 0 ≤ m ∧ 2 ∣ m
      · obtain ⟨j, hj⟩ := hc.2; rw [ite_eq_left hc, ite_eq_right (by omega), Int.cast_zero]
      · rw [ite_eq_right hc]

private lemma eval₂_T_two_injective :
    Function.Injective (Polynomial.eval₂RingHom C (T 2 : LaurentPolynomial ℤ)) := by
  intro p q hpq; ext k
  have hc := congrArg (fun f : LaurentPolynomial ℤ ↦ f.coeff (2 * (k : ℤ))) hpq
  have hev (r : ℤ[X]) :
      (Polynomial.eval₂RingHom C (T 2 : LaurentPolynomial ℤ) r).coeff (2 * k) = r.coeff k := by
    simpa [Polynomial.coe_eval₂RingHom, Int.castRingHom_int] using coeff_eval₂_T_two ℤ r (2 * k)
  rwa [hev p, hev q] at hc

/-- Substitution bridge $R_{x, y}(v^2) = v^{\ell(y)-\ell(x)} r_{x, y}(v)$. -/
theorem eval₂_T_two_bruhatRPoly (S : Type*) [CommRing S] {x y : W} (hxy : cs.BruhatLE x y) :
    Polynomial.eval₂ (C.comp (Int.castRingHom S)) (T 2 : LaurentPolynomial S)
        (cs.bruhatRPoly x y) = T ((cs.length y - cs.length x : ℕ) : ℤ) * cs.soergelRPoly S x y := by
  set d := cs.length y - cs.length x with hd; ext m
  rw [coeff_eval₂_T_two, coeff_T_mul, ← cs.mapRingHom_soergelRPoly (Int.castRingHom S) x y,
    AddMonoidAlgebra.coeff_mapRingHom]
  by_cases hc : 0 ≤ m ∧ 2 ∣ m
  · obtain ⟨k, rfl⟩ := hc.2; lift k to ℕ using (by omega)
    rw [ite_eq_left hc, show (2 * (k : ℤ) / 2).toNat = k by omega,
      cs.coeff_bruhatRPoly_of_bruhatLE hxy k, ← hd, Int.coe_castRingHom]
  · rw [ite_eq_right hc]; symm
    have hzero : (cs.soergelRPoly ℤ x y).coeff (m - (d : ℤ)) = 0 :=
      (cs.soergelRPoly_structure ℤ hxy).1 _ <| by
        by_cases hpar : (m - (d : ℤ)) ≡ (d : ℤ) [ZMOD 2]
        · obtain ⟨c, hc_eq⟩ := Int.modEq_iff_dvd.mp hpar.symm
          have hm_neg : m < 0 := by by_contra hnn; exact hc ⟨not_lt.mp hnn, ⟨d + c, by linarith⟩⟩
          exact .inl (by rw [← hd, gt_iff_lt, lt_abs]; right; omega)
        · exact .inr hpar
    rw [hzero, map_zero]

/-- Uniqueness of `cs.bruhatRPoly x y` from the substitution identity
$P(v^2) = v^{\ell(y) - \ell(x)} r_{x, y}(v)$ for $x \le y$. -/
theorem eq_bruhatRPoly_of_eval₂_T_two {x y : W} (hxy : cs.BruhatLE x y) {P : ℤ[X]}
    (hP : Polynomial.eval₂ C (T 2 : LaurentPolynomial ℤ) P =
      T ((cs.length y - cs.length x : ℕ) : ℤ) * cs.soergelRPoly ℤ x y) : P = cs.bruhatRPoly x y :=
  eval₂_T_two_injective <| hP.trans <| by
    simpa [Int.castRingHom_int] using (cs.eval₂_T_two_bruhatRPoly ℤ hxy).symm

/-- Grade-reflection $q^{\ell(y)-\ell(x)} R_{x, y}(q^{-1}) = (-1)^{\ell(y)-\ell(x)} R_{x, y}(q)$. -/
theorem reflect_bruhatRPoly (x y : W) : (cs.bruhatRPoly x y).reflect (cs.length y - cs.length x) =
    (-1 : ℤ) ^ (cs.length y - cs.length x) • cs.bruhatRPoly x y := by
  by_cases hxy : cs.BruhatLE x y
  · set d := cs.length y - cs.length x; ext k
    rw [Polynomial.coeff_reflect, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    by_cases hk : k ≤ d
    · have hbar := congrArg (fun f : LaurentPolynomial ℤ ↦ f.coeff (2 * (k : ℤ) - (d : ℤ)))
        (cs.invert_soergelRPoly ℤ hxy)
      rw [invert_apply, AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul] at hbar
      rw [Polynomial.revAt_le hk, cs.coeff_bruhatRPoly_of_bruhatLE hxy (d - k),
        cs.coeff_bruhatRPoly_of_bruhatLE hxy k]
      exact (congrArg (cs.soergelRPoly ℤ x y).coeff (by omega)).trans hbar
    · rw [Polynomial.revAt_eq_self_of_lt (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt
        ((cs.natDegree_bruhatRPoly_le x y).trans_lt (by omega)), mul_zero]
  · simp [cs.bruhatRPoly_eq_zero_of_not_bruhatLE hxy]

private lemma pow_neg_one_sub_cancel {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (-1 : ℤ) ^ (c - b) = (-1 : ℤ) ^ (c - a) * (-1 : ℤ) ^ (b - a) := by
  have hd : (c - a) + (b - a) = (c - b) + 2 * (b - a) := by omega
  calc (-1 : ℤ) ^ (c - b) = (-1 : ℤ) ^ (c - b) * ((-1 : ℤ) ^ 2) ^ (b - a) := by norm_num
    _ = (-1 : ℤ) ^ (c - a) * (-1 : ℤ) ^ (b - a) := by rw [← pow_mul, ← pow_add, ← hd, pow_add]

/-- Convolution $\sum_{x \le z \le y} (-1)^{\ell(z)-\ell(x)} R_{x,z} R_{z,y} = \delta_{x,y}$. -/
theorem sum_bruhatRPoly_mul_bruhatRPoly [DecidableEq W] (x y : W) : ∑ z ∈ cs.bruhatIccFinset x y,
    (-1 : ℤ) ^ (cs.length z - cs.length x) • (cs.bruhatRPoly x z * cs.bruhatRPoly z y) =
      if x = y then 1 else 0 := by
  by_cases hxy : cs.BruhatLE x y
  · set d := cs.length y - cs.length x
    let ev := Polynomial.eval₂RingHom C (T 2 : LaurentPolynomial ℤ)
    apply eval₂_T_two_injective; change ev _ = ev _; rw [map_sum, Finset.sum_congr rfl fun z hz ↦ by
      obtain ⟨hxz, hzy⟩ := cs.mem_bruhatIccFinset_iff.mp hz
      have hl1 := hxz.length_le; have hl2 := hzy.length_le
      have hev (u v : W) (huv : cs.BruhatLE u v) : ev (cs.bruhatRPoly u v) =
          T ((cs.length v - cs.length u : ℕ) : ℤ) * cs.soergelRPoly ℤ u v := by
        simpa [ev, Int.castRingHom_int] using cs.eval₂_T_two_bruhatRPoly ℤ huv
      have hsign : (-1 : LaurentPolynomial ℤ) ^ (cs.length z - cs.length x) =
          (-1) ^ d * (-1) ^ (cs.length y - cs.length z) := by
        have hd_add : (cs.length z - cs.length x) + (cs.length y - cs.length z) = d := by omega
        rw [← hd_add, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
      have hT : (T ↑(cs.length z - cs.length x) : LaurentPolynomial ℤ) *
          T ↑(cs.length y - cs.length z) = T (d : ℤ) := by rw [← T_add]; congr 1; omega
      change _ = (-1 : ℤ) ^ d •
        (T (d : ℤ) * (cs.soergelRPoly ℤ x z * invert (cs.soergelRPoly ℤ z y)))
      rw [map_zsmul, map_mul, hev x z hxz, hev z y hzy, cs.invert_soergelRPoly ℤ hzy,
        zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
      simp only [Int.cast_pow, Int.cast_neg, Int.cast_one, hsign, ← hT]; ring]
    rw [← Finset.smul_sum, ← Finset.mul_sum, cs.sum_soergelRPoly_mul_invert ℤ x y]
    by_cases heq : x = y <;> simp [heq, d, ev]
  · rw [cs.bruhatIccFinset_eq_empty_of_not_bruhatLE hxy, Finset.sum_empty,
      ite_eq_right (fun h : x = y ↦ hxy (h ▸ cs.bruhatLE_refl x))]

/-- Signed Bruhat $P$-kernel $(-1)^{\ell(y)-\ell(x)} R_{x,y}$ on `cs.BruhatPoset`. -/
noncomputable def signedBruhatPKernel : IncidenceAlgebra ℤ[X] cs.BruhatPoset where
  toFun a b := (-1 : ℤ) ^ (cs.length b.ofBruhatPoset - cs.length a.ofBruhatPoset) •
    cs.bruhatRPoly a.ofBruhatPoset b.ofBruhatPoset
  eq_zero_of_not_le' _ _ hab := by rw [cs.bruhatRPoly_eq_zero_of_not_bruhatLE hab, smul_zero]

/-- Unfolding identity for `cs.signedBruhatPKernel`. -/
lemma signedBruhatPKernel_def (a b : cs.BruhatPoset) : cs.signedBruhatPKernel a b =
    (-1 : ℤ) ^ (cs.length b.ofBruhatPoset - cs.length a.ofBruhatPoset) •
      cs.bruhatRPoly a.ofBruhatPoset b.ofBruhatPoset := (rfl)

/-- Evaluation formula for `cs.signedBruhatPKernel a b`. -/
@[simp, grind =] theorem signedBruhatPKernel_apply (a b : cs.BruhatPoset) :
    cs.signedBruhatPKernel a b = (-1 : ℤ) ^ (cs.length b.ofBruhatPoset - cs.length a.ofBruhatPoset)
      • cs.bruhatRPoly a.ofBruhatPoset b.ofBruhatPoset := (rfl)

/-- Unsigned Bruhat $P$-kernel $R_{x, y}$ on `cs.BruhatPoset`. -/
noncomputable def bruhatPKernel : IncidenceAlgebra ℤ[X] cs.BruhatPoset where
  toFun a b := cs.bruhatRPoly a.ofBruhatPoset b.ofBruhatPoset
  eq_zero_of_not_le' _ _ hab := cs.bruhatRPoly_eq_zero_of_not_bruhatLE hab

/-- Unfolding identity for `cs.bruhatPKernel`. -/
lemma bruhatPKernel_def (a b : cs.BruhatPoset) :
    cs.bruhatPKernel a b = cs.bruhatRPoly a.ofBruhatPoset b.ofBruhatPoset := (rfl)

/-- Evaluation formula for `cs.bruhatPKernel a b`. -/
@[simp, grind =] theorem bruhatPKernel_apply (a b : cs.BruhatPoset) :
    cs.bruhatPKernel a b = cs.bruhatRPoly a.ofBruhatPoset b.ofBruhatPoset := (rfl)

/-- Grade reflection exchanges `cs.signedBruhatPKernel` and `cs.bruhatPKernel`. -/
@[simp, grind =] theorem gradeReflect_signedBruhatPKernel :
    IncidenceAlgebra.gradeReflect cs.signedBruhatPKernel = cs.bruhatPKernel := by
  refine IncidenceAlgebra.ext fun a b _ ↦ ?_
  set d := cs.length b.ofBruhatPoset - cs.length a.ofBruhatPoset with hd
  have hcast (p : ℤ[X]) : (-1 : ℤ) ^ d • p = Polynomial.C ((-1 : ℤ) ^ d) * p := by
    simp [zsmul_eq_mul]
  rw [IncidenceAlgebra.gradeReflect_apply, signedBruhatPKernel_apply, relRank_bruhatPoset, ← hd,
    bruhatPKernel_apply, hcast, Polynomial.reflect_C_mul, cs.reflect_bruhatRPoly, ← hd, hcast,
    ← mul_assoc, ← map_mul, ← pow_add, ← two_mul, pow_mul]; norm_num

/-- Grade reflection sends `cs.bruhatPKernel` to `cs.signedBruhatPKernel`. -/
@[simp, grind =] theorem gradeReflect_bruhatPKernel :
    IncidenceAlgebra.gradeReflect cs.bruhatPKernel = cs.signedBruhatPKernel := by
  rw [← cs.gradeReflect_signedBruhatPKernel, IncidenceAlgebra.gradeReflect_gradeReflect]

/-- `cs.signedBruhatPKernel` is a two-sided Stanley $P$-kernel on `cs.BruhatPoset`. -/
theorem isPKernel_signedBruhatPKernel [DecidableEq cs.BruhatPoset] :
    IncidenceAlgebra.IsPKernel cs.signedBruhatPKernel := by
  refine IncidenceAlgebra.isPKernel_iff.mpr ⟨IncidenceAlgebra.isGradeBounded_iff.mpr fun a b _ ↦ ?_,
    IncidenceAlgebra.isUnitriangular_iff.mpr fun _ ↦ by simp, ?_⟩
  · rw [signedBruhatPKernel_apply, relRank_bruhatPoset]
    exact (Polynomial.natDegree_smul_le _ _).trans (cs.natDegree_bruhatRPoly_le _ _)
  · classical
    rw [cs.gradeReflect_signedBruhatPKernel]; refine IncidenceAlgebra.ext fun a b _ ↦ ?_
    obtain ⟨x, rfl⟩ := cs.toBruhatPoset.surjective a
    obtain ⟨y, rfl⟩ := cs.toBruhatPoset.surjective b
    rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply, cs.Icc_toBruhatPoset,
      Finset.sum_map]
    trans (-1 : ℤ) ^ (cs.length y - cs.length x) • ∑ z ∈ cs.bruhatIccFinset x y,
      (-1 : ℤ) ^ (cs.length z - cs.length x) • (cs.bruhatRPoly x z * cs.bruhatRPoly z y)
    · rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun z hz ↦ ?_
      obtain ⟨hxz, hzy⟩ := cs.mem_bruhatIccFinset_iff.mp hz
      simp only [Equiv.coe_toEmbedding, bruhatPKernel_apply, signedBruhatPKernel_apply,
        ofBruhatPoset_toBruhatPoset, mul_smul_comm, smul_smul,
        ← pow_neg_one_sub_cancel hxz.length_le hzy.length_le]
    · rw [cs.sum_bruhatRPoly_mul_bruhatRPoly x y]; by_cases hxy : x = y <;> simp [hxy]

/-- `cs.bruhatPKernel` is also a two-sided Stanley $P$-kernel on `cs.BruhatPoset`. -/
theorem isPKernel_bruhatPKernel [DecidableEq cs.BruhatPoset] :
    IncidenceAlgebra.IsPKernel cs.bruhatPKernel := by
  rw [← cs.gradeReflect_signedBruhatPKernel]; exact cs.isPKernel_signedBruhatPKernel.gradeReflect
end BruhatRPoly

/-! ### 3. Kazhdan--Lusztig Polynomials via Stanley's KLS Theorem & Constant-Term Normalization -/
section KazhdanLusztigPolynomials
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
/-- Incidence-algebra Kazhdan--Lusztig element $P \in I(\mathrm{BruhatPoset}, \mathbb{Z}[X])$. -/
noncomputable def klIncidence : IncidenceAlgebra ℤ[X] cs.BruhatPoset :=
  @IncidenceAlgebra.leftKLS ℤ cs.BruhatPoset _ _ _ _ (Classical.decEq _) cs.bruhatPKernel

/-- Unfolding identity for `cs.klIncidence` as `IncidenceAlgebra.leftKLS cs.bruhatPKernel`. -/
lemma klIncidence_def [DecidableEq cs.BruhatPoset] :
    cs.klIncidence = IncidenceAlgebra.leftKLS cs.bruhatPKernel :=
  (@IncidenceAlgebra.IsPKernel.isLeftKLS_leftKLS_of_torsionFree ℤ cs.BruhatPoset _ _ _ _
    (Classical.decEq _) _ _ (@isPKernel_bruhatPKernel _ _ _ _ cs (Classical.decEq _))).unique
    cs.isPKernel_bruhatPKernel.isLeftKLS_leftKLS_of_torsionFree

/-- `cs.klIncidence` is the unique left KLS function of `cs.bruhatPKernel` on `cs.BruhatPoset`. -/
theorem isLeftKLS_klIncidence : IncidenceAlgebra.IsLeftKLS cs.bruhatPKernel cs.klIncidence := by
  classical exact cs.klIncidence_def ▸ cs.isPKernel_bruhatPKernel.isLeftKLS_leftKLS_of_torsionFree

/-- Unique existence of the left KLS function associated to `cs.bruhatPKernel`. -/
theorem existsUnique_isLeftKLS_bruhatPKernel :
    ∃! P : IncidenceAlgebra ℤ[X] cs.BruhatPoset, IncidenceAlgebra.IsLeftKLS cs.bruhatPKernel P :=
  ⟨cs.klIncidence, cs.isLeftKLS_klIncidence, fun _ hP ↦ hP.unique cs.isLeftKLS_klIncidence⟩

/-- Kazhdan--Lusztig polynomial $P_{x, w}(q) \in \mathbb{Z}[q]$ ($x, w \in W$). -/
noncomputable def klPoly (x w : W) : ℤ[X] :=
  cs.klIncidence (cs.toBruhatPoset x) (cs.toBruhatPoset w)

/-- Unfolding identity for `cs.klPoly`. -/
lemma klPoly_def (x w : W) :
    cs.klPoly x w = cs.klIncidence (cs.toBruhatPoset x) (cs.toBruhatPoset w) := (rfl)

/-- Evaluation of `cs.klIncidence a b` in terms of `cs.klPoly`. -/
@[simp, grind =] theorem klIncidence_apply (a b : cs.BruhatPoset) :
    cs.klIncidence a b = cs.klPoly a.ofBruhatPoset b.ofBruhatPoset := by simp [cs.klPoly_def]

/-- Diagonal normalization $P_{w, w}(q) = 1$. -/
@[simp, grind =] theorem klPoly_self (w : W) : cs.klPoly w w = 1 :=
  cs.isLeftKLS_klIncidence.isUnitriangular.apply_self (cs.toBruhatPoset w)

/-- Support vanishing $P_{x, w}(q) = 0$ for $x \not\le w$. -/
theorem klPoly_eq_zero_of_not_bruhatLE {x w : W} (hxw : ¬cs.BruhatLE x w) : cs.klPoly x w = 0 :=
  cs.klIncidence.apply_eq_zero_of_not_le (by rwa [cs.toBruhatPoset_le_iff])

/-- Degree bound $\deg P_{x, w} \le \ell(w) - \ell(x)$. -/
theorem natDegree_klPoly_le (x w : W) : (cs.klPoly x w).natDegree ≤ cs.length w - cs.length x := by
  by_cases hxw : cs.BruhatLE x w
  · rw [cs.klPoly_def, ← cs.relRank_toBruhatPoset]
    exact cs.isLeftKLS_klIncidence.isGradeBounded.natDegree_le (cs.toBruhatPoset_le_iff.mpr hxw)
  · rw [cs.klPoly_eq_zero_of_not_bruhatLE hxw, Polynomial.natDegree_zero]; exact Nat.zero_le _

/-- Vanishing of $[q^k](P_{x, w})$ whenever $x < w$ and $\ell(w) - \ell(x) \le 2k$. -/
theorem coeff_klPoly_eq_zero_of_lt {x w : W} (hxw : cs.BruhatLE x w) (hne : x ≠ w) {k : ℕ}
    (hk : cs.length w - cs.length x ≤ 2 * k) : (cs.klPoly x w).coeff k = 0 :=
  cs.isLeftKLS_klIncidence.hasStrictHalfRankDegree.coeff_eq_zero
    (cs.toBruhatPoset_lt_iff.mpr ⟨hxw, hne⟩) (by rwa [cs.relRank_toBruhatPoset])

/-- Strict half-rank degree bound $\deg P_{x, w} \le (\ell(w) - \ell(x) - 1) / 2$ for $x < w$. -/
theorem natDegree_klPoly_le_half_of_lt {x w : W} (hxw : cs.BruhatLE x w) (hne : x ≠ w) :
    (cs.klPoly x w).natDegree ≤ (cs.length w - cs.length x - 1) / 2 := by
  have hlt := hxw.length_lt_of_ne hne; exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    fun _ _ ↦ cs.coeff_klPoly_eq_zero_of_lt hxw hne (by omega)

/-- KL involution $q^{\ell(w)-\ell(x)} P_{x,w}(q^{-1}) = \sum_{x \le z \le w} R_{x,z} P_{z,w}$. -/
theorem reflect_klPoly_eq_sum_bruhatIccFinset (x w : W) :
    (cs.klPoly x w).reflect (cs.length w - cs.length x) =
      ∑ z ∈ cs.bruhatIccFinset x w, cs.bruhatRPoly x z * cs.klPoly z w := by
  have hid := congrFun (DFunLike.congr_fun cs.isLeftKLS_klIncidence.gradeReflect_eq
    (cs.toBruhatPoset x)) (cs.toBruhatPoset w)
  rw [IncidenceAlgebra.gradeReflect_apply, cs.relRank_toBruhatPoset, ← cs.klPoly_def,
    IncidenceAlgebra.mul_apply, cs.Icc_toBruhatPoset, Finset.sum_map] at hid
  exact hid.trans (Finset.sum_congr rfl fun z _ ↦ by simp [bruhatPKernel_apply, ← cs.klPoly_def])

/-- Alternating Euler sum $\sum_{x \le z \le w} (-1)^{\ell(z)-\ell(x)} = 0$ for $x \neq w$. -/
theorem sum_bruhatIccFinset_neg_one_pow {x w : W} (hne : x ≠ w) :
    ∑ z ∈ cs.bruhatIccFinset x w, (-1 : ℤ) ^ (cs.length z - cs.length x) = 0 := by
  classical
  have hc := congrArg (fun p : ℤ[X] ↦ p.coeff 0) (cs.sum_bruhatRPoly_mul_bruhatRPoly x w)
  rw [ite_eq_right hne, Polynomial.coeff_zero, Polynomial.finsetSum_coeff,
    Finset.sum_congr rfl fun z hz ↦ by
      obtain ⟨hxz, hzw⟩ := cs.mem_bruhatIccFinset_iff.mp hz
      rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Polynomial.mul_coeff_zero,
        cs.coeff_zero_bruhatRPoly hxz, cs.coeff_zero_bruhatRPoly hzw, ← mul_assoc, ← pow_add,
        ← two_mul, pow_mul, show (-1 : ℤ) ^ 2 = 1 by decide, one_pow, one_mul,
        pow_neg_one_sub_cancel hxz.length_le hzw.length_le], ← Finset.mul_sum] at hc
  exact (mul_eq_zero.mp hc).resolve_left (pow_ne_zero _ (by decide))

/-- **Constant-term normalization**: $P_{x, w}(0) = 1$ for every Bruhat pair $x \le w$. -/
theorem coeff_zero_klPoly_of_bruhatLE {x w : W} (hxw : cs.BruhatLE x w) :
    (cs.klPoly x w).coeff 0 = 1 := by
  induction hn : cs.length w - cs.length x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    obtain rfl | hne := eq_or_ne x w; · simp
    · classical
      have hlhs0 : ((cs.klPoly x w).reflect (cs.length w - cs.length x)).coeff 0 = 0 := by
        simpa [IncidenceAlgebra.gradeReflect_apply, cs.relRank_toBruhatPoset, ← cs.klPoly_def] using
          cs.isLeftKLS_klIncidence.hasStrictHalfRankDegree.coeff_zero_gradeReflect_eq_zero
            (cs.toBruhatPoset_lt_iff.mpr ⟨hxw, hne⟩)
      have href :=
        congrArg (fun p : ℤ[X] ↦ p.coeff 0) (cs.reflect_klPoly_eq_sum_bruhatIccFinset x w)
      have hx_mem := cs.mem_bruhatIccFinset_iff.mpr ⟨cs.bruhatLE_refl x, hxw⟩
      rw [hlhs0, Polynomial.finsetSum_coeff, ← Finset.add_sum_erase _ _ hx_mem,
        cs.bruhatRPoly_self, one_mul] at href
      rw [Finset.sum_congr rfl fun z hz ↦ by
        obtain ⟨hzx, hz_icc⟩ := Finset.mem_erase.mp hz
        obtain ⟨hxz, hzw⟩ := cs.mem_bruhatIccFinset_iff.mp hz_icc
        have hl1 := hxz.length_lt_of_ne hzx.symm; have hl2 := hzw.length_le
        rw [Polynomial.mul_coeff_zero, cs.coeff_zero_bruhatRPoly hxz,
          ih (cs.length w - cs.length z) (by omega) hzw rfl, mul_one]] at href
      have heuler := cs.sum_bruhatIccFinset_neg_one_pow hne
      rw [← Finset.add_sum_erase _ _ hx_mem, Nat.sub_self, pow_zero] at heuler; linarith

/-- Constant-term evaluation $P_{x, w}(0) = 1$ for $x \le w$. -/
theorem eval_zero_klPoly_of_bruhatLE {x w : W} (hxw : cs.BruhatLE x w) :
    (cs.klPoly x w).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, cs.coeff_zero_klPoly_of_bruhatLE hxw]

/-- Nonvanishing $P_{x, w}(q) \neq 0$ for every Bruhat pair $x \le w$. -/
theorem klPoly_ne_zero_of_bruhatLE {x w : W} (hxw : cs.BruhatLE x w) : cs.klPoly x w ≠ 0 :=
  fun h ↦ by have hc := cs.coeff_zero_klPoly_of_bruhatLE hxw; simp [h] at hc
end KazhdanLusztigPolynomials

end CoxeterSystem

end
