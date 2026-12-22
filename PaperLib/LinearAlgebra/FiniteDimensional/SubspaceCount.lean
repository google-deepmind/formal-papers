module

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness

/-!
# Subspace Intersection Existence and Enumeration over Division Rings

This module develops the existence, dimension-bound characterization, and enumeration of subspaces
over arbitrary and finite division rings on top of the Gaussian $q$-binomial coefficients
`qBinom`:
- Over any division ring $F$, adjoining a single vector outside $b \sqcup a$ leaves the
  intersection with $a$ unchanged (`Submodule.sup_span_singleton_inf_eq_of_notMem_sup`,
  `Submodule.notMem_sup_of_le_of_inf_le`, `Submodule.sup_span_singleton_eq_of_le_of_finrank_eq`).
- Over any division ring $F$ and finite-dimensional left vector space $V$, sharp dimension-bound
  characterizations govern the existence of subspaces contained in $a$, subspaces meeting $a$ in a
  prescribed subspace $w \le a$, and $k$-dimensional subspaces meeting $a$ in dimension $h$
  (`Submodule.exists_le_and_finrank_eq`, `Submodule.exists_le_and_finrank_eq_iff`,
  `Submodule.exists_finrank_eq_add_and_inf_eq`, `Submodule.exists_finrank_eq_add_and_inf_eq_iff`,
  `Submodule.exists_finrank_eq_and_finrank_inf_eq`,
  `Submodule.exists_finrank_eq_and_finrank_inf_eq_iff`).
- Over a finite division ring $F$ of cardinality $q$, both `Finset`-filter and `Nat.card` formulas
  enumerate $k$-dimensional subspaces, $h$-dimensional subspaces of $a$, subspaces in an order
  interval $[u, a]$, subspaces of prescribed dimension and exact intersection $b \sqcap a = w$, and
  $k$-dimensional subspaces meeting $a$ in dimension $h$
  (`Submodule.card_finrank_eq_add_and_inf_eq`, `Submodule.card_finrank_eq`,
  `Submodule.card_le_and_finrank_eq`, `Submodule.card_le_and_le_and_finrank_eq`,
  `Submodule.card_finrank_eq_and_finrank_inf_eq`, `Submodule.natCard_finrank_eq_add_and_inf_eq`,
  `Submodule.natCard_finrank_eq`, `Submodule.natCard_le_and_finrank_eq`,
  `Submodule.natCard_le_and_le_and_finrank_eq`, `Submodule.natCard_finrank_eq_and_finrank_inf_eq`).
- Double-counting $k$-dimensional subspaces of $V$ according to their intersection dimension with
  $a \le V$ yields the $q$-Vandermonde identity (`Submodule.qBinom_eq_sum_finrank_inf`), and
  specializing to $\mathbb{F}_2^3$ evaluates the counts of lines and planes to $7$
  (`Submodule.natCard_finrank_one_zmod_two_fin_three`,
  `Submodule.natCard_finrank_two_zmod_two_fin_three`).

## Main declarations

- `Submodule.sup_span_singleton_inf_eq_of_notMem_sup`, `Submodule.notMem_sup_of_le_of_inf_le`,
  `Submodule.sup_span_singleton_eq_of_le_of_finrank_eq`: intersection invariance and hyperplane
  complement lemmas for adjoining a single vector over a division ring.
- `Submodule.exists_le_and_finrank_eq`, `Submodule.exists_le_and_finrank_eq_iff`,
  `Submodule.exists_finrank_eq_add_and_inf_eq`, `Submodule.exists_finrank_eq_add_and_inf_eq_iff`,
  `Submodule.exists_finrank_eq_and_finrank_inf_eq`,
  `Submodule.exists_finrank_eq_and_finrank_inf_eq_iff`: existence and exact dimension-inequality
  characterizations of subspaces with prescribed containment, exact intersection, or intersection
  dimension over a division ring.
- `Submodule.card_finrank_eq_add_and_inf_eq`, `Submodule.card_finrank_eq`,
  `Submodule.card_le_and_finrank_eq`, `Submodule.card_le_and_le_and_finrank_eq`,
  `Submodule.card_finrank_eq_and_finrank_inf_eq`: `Finset`-filter subspace, interval, and
  prescribed-intersection counting formulas over a finite division ring.
- `Submodule.natCard_finrank_eq_add_and_inf_eq`, `Submodule.natCard_finrank_eq`,
  `Submodule.natCard_le_and_finrank_eq`, `Submodule.natCard_le_and_le_and_finrank_eq`,
  `Submodule.natCard_finrank_eq_and_finrank_inf_eq`: `Nat.card` subspace, interval, and
  prescribed-intersection counting formulas over a finite division ring.
- `Submodule.qBinom_eq_sum_finrank_inf`: $q$-Vandermonde convolution identity obtained by
  partitioning $k$-dimensional subspaces by intersection dimension with a fixed subspace.
- `Submodule.natCard_finrank_one_zmod_two_fin_three`,
  `Submodule.natCard_finrank_two_zmod_two_fin_three`: concrete evaluation of the $7$ lines and $7$
  planes of the Fano geometry on $\mathbb{F}_2^3$.
-/

@[expose] public section

section SubmoduleSpanInf

namespace Submodule

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- Over any division ring $F$, if $a, b \le V$ are subspaces and $v \notin b \sqcup a$, then
adjoining the line $F \cdot v$ to $b$ does not enlarge its intersection with $a$:
$(b \sqcup F \cdot v) \sqcap a = b \sqcap a$. -/
theorem sup_span_singleton_inf_eq_of_notMem_sup {a b : Submodule F V} {v : V}
    (hv : v ∉ b ⊔ a) : (b ⊔ F ∙ v) ⊓ a = b ⊓ a := by
  refine le_antisymm ?_ (inf_le_inf_right a le_sup_left)
  intro x hx
  rcases mem_inf.mp hx with ⟨hxbv, hxa⟩
  rw [mem_sup] at hxbv
  obtain ⟨y, hyb, z, hzv, rfl⟩ := hxbv
  rw [mem_span_singleton] at hzv
  obtain ⟨c, rfl⟩ := hzv
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_smul, add_zero] at hxa ⊢
    exact ⟨hyb, hxa⟩
  · exfalso
    apply hv
    have hcv : c • v ∈ b ⊔ a := by
      have h1 : y + c • v ∈ b ⊔ a := mem_sup_right hxa
      have h2 : y ∈ b ⊔ a := mem_sup_left hyb
      simpa using sub_mem h1 h2
    simpa [smul_smul, inv_mul_cancel₀ hc] using smul_mem (b ⊔ a) c⁻¹ hcv

/-- Over any division ring $F$, if $b \le b'$ are subspaces with $b' \sqcap a \le b$, then any
vector $v \in b' \setminus b$ lies outside $b \sqcup a$. -/
theorem notMem_sup_of_le_of_inf_le {a b b' : Submodule F V} {v : V} (hbb' : b ≤ b')
    (hb'a : b' ⊓ a ≤ b) (hvb' : v ∈ b') (hvb : v ∉ b) : v ∉ b ⊔ a := by
  intro hv
  rw [mem_sup] at hv
  obtain ⟨y, hyb, z, hza, rfl⟩ := hv
  have hzb' : z ∈ b' := by simpa using sub_mem hvb' (hbb' hyb)
  have hzb : z ∈ b := hb'a ⟨hzb', hza⟩
  exact hvb (add_mem hyb hzb)

end Submodule

end SubmoduleSpanInf

section SubspaceExistence

namespace Submodule

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- In a finite-dimensional left vector space $V$ over a division ring $F$, if $b \le b'$ are
subspaces with $\dim_F b' = \dim_F b + 1$ and $v \in b' \setminus b$, then
$b \sqcup F \cdot v = b'$. -/
theorem sup_span_singleton_eq_of_le_of_finrank_eq {b b' : Submodule F V} {v : V}
    (hbb' : b ≤ b') (hvb' : v ∈ b') (hvb : v ∉ b)
    (hdim : Module.finrank F b' = Module.finrank F b + 1) : b ⊔ F ∙ v = b' := by
  have hle : b ⊔ F ∙ v ≤ b' := sup_le hbb' (span_le.mpr (Set.singleton_subset_iff.mpr hvb'))
  refine eq_of_le_of_finrank_eq hle ?_
  rw [finrank_sup_span_singleton hvb, hdim]

private lemma finrank_sup_eq_of_inf_eq {a b w : Submodule F V} {d : ℕ} (hwa : w ≤ a)
    (hdim : Module.finrank F b = Module.finrank F w + d) (hba : b ⊓ a = w) :
    Module.finrank F ↥(b ⊔ a) = Module.finrank F a + d := by
  have hle : Module.finrank F w ≤ Module.finrank F a := finrank_mono hwa
  have hsup := finrank_sup_add_finrank_inf_eq b a
  rw [hba, hdim] at hsup
  omega

/-- Let $V$ be a finite-dimensional left vector space over a division ring $F$, and let $a \le V$
be a subspace. For every $h \in \mathbb{N}$ with $h \le \dim_F a$, there exists an $h$-dimensional
subspace $w \le a$. -/
theorem exists_le_and_finrank_eq (a : Submodule F V) {h : ℕ}
    (hha : h ≤ Module.finrank F a) :
    ∃ w : Submodule F V, w ≤ a ∧ Module.finrank F w = h := by
  induction h with
  | zero => exact ⟨⊥, bot_le, finrank_bot F V⟩
  | succ h ih =>
    obtain ⟨w, hwa, hdimw⟩ := ih (Nat.le_of_succ_le hha)
    have hnotle : ¬ a ≤ w := fun haw ↦ by
      have := finrank_mono haw
      omega
    obtain ⟨v, hva, hvw⟩ := not_le_iff_exists_mem_notMem.mp hnotle
    refine ⟨w ⊔ F ∙ v, sup_le hwa (span_le.mpr (Set.singleton_subset_iff.mpr hva)), ?_⟩
    rw [finrank_sup_span_singleton hvw, hdimw]

/-- Let $V$ be a finite-dimensional left vector space over a division ring $F$, and let $a \le V$
be a subspace. An $h$-dimensional subspace $w \le a$ exists if and only if $h \le \dim_F a$. -/
theorem exists_le_and_finrank_eq_iff (a : Submodule F V) {h : ℕ} :
    (∃ w : Submodule F V, w ≤ a ∧ Module.finrank F w = h) ↔ h ≤ Module.finrank F a := by
  refine ⟨?_, exists_le_and_finrank_eq a⟩
  rintro ⟨w, hwa, rfl⟩
  exact finrank_mono hwa

/-- Let $V$ be a finite-dimensional left vector space over a division ring $F$, and let
$w \le a \le V$ be subspaces. For any $d \in \mathbb{N}$ with $d \le \dim_F V - \dim_F a$, there
exists a subspace $b \le V$ of dimension $\dim_F w + d$ satisfying $b \sqcap a = w$. -/
theorem exists_finrank_eq_add_and_inf_eq (a w : Submodule F V) (hwa : w ≤ a) {d : ℕ}
    (hd : d ≤ Module.finrank F V - Module.finrank F a) :
    ∃ b : Submodule F V, Module.finrank F b = Module.finrank F w + d ∧ b ⊓ a = w := by
  induction d with
  | zero => exact ⟨w, (Nat.add_zero _).symm, inf_eq_left.mpr hwa⟩
  | succ d ih =>
    obtain ⟨b, hdimb, hba⟩ := ih (Nat.le_of_succ_le hd)
    have hdim_sup : Module.finrank F ↥(b ⊔ a) = Module.finrank F a + d :=
      finrank_sup_eq_of_inf_eq hwa hdimb hba
    have ha_le : Module.finrank F a ≤ Module.finrank F V := Submodule.finrank_le a
    have hnot_top : ¬ (⊤ : Submodule F V) ≤ b ⊔ a := fun htop ↦ by
      have hle := finrank_mono htop
      rw [finrank_top, hdim_sup] at hle
      omega
    obtain ⟨v, -, hv⟩ := not_le_iff_exists_mem_notMem.mp hnot_top
    have hvb : v ∉ b := fun h ↦ hv (mem_sup_left h)
    refine ⟨b ⊔ F ∙ v, ?_, (sup_span_singleton_inf_eq_of_notMem_sup hv).trans hba⟩
    rw [finrank_sup_span_singleton hvb, hdimb, add_assoc]

/-- Let $V$ be a finite-dimensional left vector space over a division ring $F$, and let
$w \le a \le V$ be subspaces. For any $d \in \mathbb{N}$, a subspace $b \le V$ of dimension
$\dim_F w + d$ satisfying $b \sqcap a = w$ exists if and only if $d \le \dim_F V - \dim_F a$. -/
theorem exists_finrank_eq_add_and_inf_eq_iff (a w : Submodule F V) (hwa : w ≤ a) {d : ℕ} :
    (∃ b : Submodule F V, Module.finrank F b = Module.finrank F w + d ∧ b ⊓ a = w) ↔
      d ≤ Module.finrank F V - Module.finrank F a := by
  refine ⟨?_, exists_finrank_eq_add_and_inf_eq a w hwa⟩
  rintro ⟨b, hdim, hba⟩
  have hsup : Module.finrank F ↥(b ⊔ a) = Module.finrank F a + d :=
    finrank_sup_eq_of_inf_eq hwa hdim hba
  have hle : Module.finrank F ↥(b ⊔ a) ≤ Module.finrank F V := Submodule.finrank_le (b ⊔ a)
  omega

/-- Let $V$ be a finite-dimensional left vector space over a division ring $F$, and let $a \le V$
be a subspace. If $h \le \dim_F a$, $h \le k$, and $k - h \le \dim_F V - \dim_F a$, then there
exists a $k$-dimensional subspace $b \le V$ whose intersection $b \sqcap a$ has dimension $h$. -/
theorem exists_finrank_eq_and_finrank_inf_eq (a : Submodule F V) {h k : ℕ}
    (hha : h ≤ Module.finrank F a) (hhk : h ≤ k)
    (hkh : k - h ≤ Module.finrank F V - Module.finrank F a) :
    ∃ b : Submodule F V, Module.finrank F b = k ∧ Module.finrank F ↥(b ⊓ a) = h := by
  obtain ⟨w, hwa, hdimw⟩ := exists_le_and_finrank_eq a hha
  obtain ⟨b, hdimb, hba⟩ := exists_finrank_eq_add_and_inf_eq a w hwa hkh
  refine ⟨b, ?_, hba.symm ▸ hdimw⟩
  rw [hdimb, hdimw, Nat.add_sub_of_le hhk]

/-- Let $V$ be a finite-dimensional left vector space over a division ring $F$, and let $a \le V$
be a subspace. A $k$-dimensional subspace $b \le V$ with $\dim_F(b \sqcap a) = h$ exists if and
only if $h \le \dim_F a$, $h \le k$, and $k - h \le \dim_F V - \dim_F a$. -/
theorem exists_finrank_eq_and_finrank_inf_eq_iff (a : Submodule F V) {h k : ℕ} :
    (∃ b : Submodule F V, Module.finrank F b = k ∧ Module.finrank F ↥(b ⊓ a) = h) ↔
      h ≤ Module.finrank F a ∧ h ≤ k ∧ k - h ≤ Module.finrank F V - Module.finrank F a := by
  refine ⟨?_, fun ⟨hha, hhk, hkh⟩ ↦ exists_finrank_eq_and_finrank_inf_eq a hha hhk hkh⟩
  rintro ⟨b, rfl, rfl⟩
  have h1 : Module.finrank F ↥(b ⊓ a) ≤ Module.finrank F a := finrank_mono inf_le_right
  have h2 : Module.finrank F ↥(b ⊓ a) ≤ Module.finrank F b := finrank_mono inf_le_left
  have hsup := finrank_sup_add_finrank_inf_eq b a
  have hle : Module.finrank F ↥(b ⊔ a) ≤ Module.finrank F V := Submodule.finrank_le (b ⊔ a)
  exact ⟨h1, h2, by omega⟩

end Submodule

end SubspaceExistence

section SubspaceCountingBij

namespace Submodule

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] [Fintype V]

private lemma card_le_and_finrank_eq_and_le_eq_card_comap (w b' : Submodule F V) [Fintype b']
    (hwb' : w ≤ b') (k : ℕ)
    [DecidablePred fun b : Submodule F V ↦ b ≤ b' ∧ Module.finrank F b = k ∧ w ≤ b]
    [DecidablePred fun u : Submodule F b' ↦
      Module.finrank F u = k ∧ u ⊓ w.comap b'.subtype = w.comap b'.subtype] :
    (Finset.univ.filter (fun b : Submodule F V ↦ b ≤ b' ∧ Module.finrank F b = k ∧ w ≤ b)).card =
      (Finset.univ.filter
        (fun u : Submodule F b' ↦
          Module.finrank F u = k ∧ u ⊓ w.comap b'.subtype = w.comap b'.subtype)).card := by
  refine Finset.card_bij' (fun b _ ↦ b.comap b'.subtype) (fun u _ ↦ u.map b'.subtype) ?_ ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    refine ⟨?_, inf_eq_right.mpr (comap_mono hb.2.2)⟩
    rw [← hb.2.1]
    exact (comapSubtypeEquivOfLe hb.1).finrank_eq
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, inf_eq_right] at hu ⊢
    refine ⟨map_subtype_le b' u, ?_, ?_⟩
    · rw [← hu.1]
      exact (equivMapOfInjective b'.subtype b'.injective_subtype u).symm.finrank_eq
    · exact (inf_eq_right.mpr hwb').symm.trans_le (map_comap_subtype b' w ▸ map_mono hu.2)
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rw [map_comap_subtype, inf_eq_right.mpr hb.1]
  · intro u _
    exact comap_map_eq_of_injective b'.injective_subtype u

private lemma card_sigma_notMem_sup_eq_card_sigma (a w : Submodule F V) (d : ℕ)
    [DecidablePred fun b : Submodule F V ↦ Module.finrank F b = Module.finrank F w + d ∧ b ⊓ a = w]
    [∀ b : Submodule F V, DecidablePred fun v : V ↦ v ∉ b ⊔ a]
    [DecidablePred fun b' : Submodule F V ↦
      Module.finrank F b' = Module.finrank F w + (d + 1) ∧ b' ⊓ a = w]
    [∀ b' : Submodule F V, DecidablePred fun b : Submodule F V ↦
      b ≤ b' ∧ Module.finrank F b = Module.finrank F w + d ∧ w ≤ b]
    [∀ b' b : Submodule F V, DecidablePred fun v : V ↦ v ∈ b' ∧ v ∉ b] :
    ((Finset.univ.filter
        (fun b : Submodule F V ↦ Module.finrank F b = Module.finrank F w + d ∧ b ⊓ a = w)).sigma
      (fun b ↦ Finset.univ.filter (fun v : V ↦ v ∉ b ⊔ a))).card =
      ((Finset.univ.filter
          (fun b' : Submodule F V ↦
            Module.finrank F b' = Module.finrank F w + (d + 1) ∧ b' ⊓ a = w)).sigma
        (fun b' ↦
          (Finset.univ.filter
              (fun b : Submodule F V ↦
                b ≤ b' ∧ Module.finrank F b = Module.finrank F w + d ∧ w ≤ b)).sigma
            (fun b ↦ Finset.univ.filter (fun v : V ↦ v ∈ b' ∧ v ∉ b)))).card := by
  refine Finset.card_bij' (fun p _ ↦ ⟨p.1 ⊔ F ∙ p.2, ⟨p.1, p.2⟩⟩) (fun q _ ↦ ⟨q.2.1, q.2.2⟩) ?_ ?_
    ?_ ?_
  · rintro ⟨b, v⟩ hbv
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hbv ⊢
    have hvb : v ∉ b := fun h ↦ hbv.2 (mem_sup_left h)
    refine ⟨⟨?_, sup_span_singleton_inf_eq_of_notMem_sup hbv.2 ▸ hbv.1.2⟩,
      ⟨le_sup_left, hbv.1.1, hbv.1.2 ▸ inf_le_left⟩,
      mem_sup_right (mem_span_singleton_self v), hvb⟩
    rw [finrank_sup_span_singleton hvb, hbv.1.1, add_assoc]
  · rintro ⟨b', b, v⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    have hba : b ⊓ a = w :=
      le_antisymm (hq.1.2 ▸ inf_le_inf_right a hq.2.1.1)
        (le_inf hq.2.1.2.2 (hq.1.2 ▸ inf_le_right))
    refine ⟨⟨hq.2.1.2.1, hba⟩,
      notMem_sup_of_le_of_inf_le hq.2.1.1 (hq.1.2.trans_le hq.2.1.2.2) hq.2.2.1 hq.2.2.2⟩
  · rintro ⟨b, v⟩ _
    rfl
  · rintro ⟨b', b, v⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    ext1
    · exact sup_span_singleton_eq_of_le_of_finrank_eq hq.2.1.1 hq.2.2.1 hq.2.2.2
        (by rw [hq.1.1, hq.2.1.2.1, add_assoc])
    · rfl

end Submodule

end SubspaceCountingBij

section SubspaceCountingFintype

namespace Submodule

variable {F V : Type*} [DivisionRing F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]

private lemma card_filter_mem (U : Submodule F V) [DecidablePred (· ∈ U)] :
    (Finset.univ.filter (· ∈ U)).card = Fintype.card F ^ Module.finrank F U := by
  rw [← Fintype.card_subtype]
  exact Module.card_eq_pow_finrank (K := F) (V := U)

private lemma card_filter_notMem (U : Submodule F V) [DecidablePred (· ∉ U)] :
    (Finset.univ.filter (· ∉ U)).card =
      Fintype.card F ^ Module.finrank F V - Fintype.card F ^ Module.finrank F U := by
  classical
  rw [Finset.filter_congr_decidable (p := (· ∉ U))]
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) (p := (· ∈ U))
  rw [Finset.card_univ, card_filter_mem U, Module.card_eq_pow_finrank (K := F) (V := V)] at h1
  omega

private lemma card_filter_mem_and_notMem {U U' : Submodule F V} (h : U ≤ U')
    [DecidablePred fun v : V ↦ v ∈ U' ∧ v ∉ U] :
    (Finset.univ.filter (fun v : V ↦ v ∈ U' ∧ v ∉ U)).card =
      Fintype.card F ^ Module.finrank F U' - Fintype.card F ^ Module.finrank F U := by
  classical
  rw [Finset.filter_congr_decidable (p := fun v : V ↦ v ∈ U' ∧ v ∉ U)]
  have h1 :=
    Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (· ∈ U')) (p := (· ∈ U))
  have heq1 : (Finset.univ.filter (· ∈ U')).filter (· ∈ U) = Finset.univ.filter (· ∈ U) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    exact fun hv ↦ h hv
  have heq2 :
      (Finset.univ.filter (· ∈ U')).filter (· ∉ U) =
        Finset.univ.filter (fun v : V ↦ v ∈ U' ∧ v ∉ U) := by
    ext v
    simp [Finset.mem_filter]
  rw [heq1, heq2, card_filter_mem U, card_filter_mem U'] at h1
  omega

private lemma card_sigma_notMem_sup_eq_mul (a w : Submodule F V) (hwa : w ≤ a) (d : ℕ)
    [DecidablePred fun b : Submodule F V ↦ Module.finrank F b = Module.finrank F w + d ∧ b ⊓ a = w]
    [∀ b : Submodule F V, DecidablePred fun v : V ↦ v ∉ b ⊔ a] :
    ((Finset.univ.filter
        (fun b : Submodule F V ↦ Module.finrank F b = Module.finrank F w + d ∧ b ⊓ a = w)).sigma
      (fun b ↦ Finset.univ.filter (fun v : V ↦ v ∉ b ⊔ a))).card =
      (Finset.univ.filter
        (fun b : Submodule F V ↦ Module.finrank F b = Module.finrank F w + d ∧ b ⊓ a = w)).card *
        (Fintype.card F ^ Module.finrank F V - Fintype.card F ^ (Module.finrank F a + d)) := by
  rw [Finset.card_sigma, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
  rw [card_filter_notMem (b ⊔ a), finrank_sup_eq_of_inf_eq hwa hb.1 hb.2]

private lemma card_sigma_mem_and_notMem_eq_mul (w b' : Submodule F V) {h d : ℕ}
    (hb' : Module.finrank F b' = h + (d + 1))
    [DecidablePred fun b : Submodule F V ↦ b ≤ b' ∧ Module.finrank F b = h + d ∧ w ≤ b]
    [∀ b : Submodule F V, DecidablePred fun v : V ↦ v ∈ b' ∧ v ∉ b] :
    ((Finset.univ.filter
        (fun b : Submodule F V ↦ b ≤ b' ∧ Module.finrank F b = h + d ∧ w ≤ b)).sigma
      (fun b ↦ Finset.univ.filter (fun v : V ↦ v ∈ b' ∧ v ∉ b))).card =
      (Finset.univ.filter
        (fun b : Submodule F V ↦ b ≤ b' ∧ Module.finrank F b = h + d ∧ w ≤ b)).card *
        (Fintype.card F ^ (h + d + 1) - Fintype.card F ^ (h + d)) := by
  rw [Finset.card_sigma, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
  rw [card_filter_mem_and_notMem hb.1, hb', hb.2.1, add_assoc]

/-- Let $V$ be a finite left vector space over a finite division ring $F$ of cardinality $q = |F|$,
and let $w \le a \le V$ be subspaces. For every $d \in \mathbb{N}$, the number of subspaces
$b \le V$ of dimension $\dim_F w + d$ satisfying $b \sqcap a = w$ is
$\binom{\dim_F V - \dim_F a}{d}_q q^{(\dim_F a - \dim_F w) d}$. -/
theorem card_finrank_eq_add_and_inf_eq (a w : Submodule F V) (hwa : w ≤ a) (d : ℕ)
    [DecidablePred fun b : Submodule F V ↦
      Module.finrank F b = Module.finrank F w + d ∧ b ⊓ a = w] :
    (Finset.univ.filter
      (fun b : Submodule F V ↦ Module.finrank F b = Module.finrank F w + d ∧ b ⊓ a = w)).card =
      qBinom (Fintype.card F) (Module.finrank F V - Module.finrank F a) d *
        Fintype.card F ^ ((Module.finrank F a - Module.finrank F w) * d) := by
  classical
  rw [Finset.filter_congr_decidable]
  induction d generalizing V with
  | zero =>
    have heq : Finset.univ.filter
        (fun b : Submodule F V ↦ Module.finrank F b = Module.finrank F w + 0 ∧ b ⊓ a = w) =
        {w} := Finset.ext fun b ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_zero, Finset.mem_singleton]
      exact ⟨fun ⟨hdim, hba⟩ ↦ (eq_of_le_of_finrank_eq (hba ▸ inf_le_left) hdim.symm).symm,
        fun h ↦ ⟨by rw [h], by rw [h, inf_eq_left.mpr hwa]⟩⟩
    rw [heq]
    simp
  | succ d ih =>
    rcases le_or_gt (Module.finrank F a + d) (Module.finrank F V) with hmd | hgt
    · have hbij := card_sigma_notMem_sup_eq_card_sigma a w d
      rw [card_sigma_notMem_sup_eq_mul a w hwa d, ih a w hwa] at hbij
      have hrhs :
          ((Finset.univ.filter
              (fun b' : Submodule F V ↦
                Module.finrank F b' = Module.finrank F w + (d + 1) ∧ b' ⊓ a = w)).sigma
            (fun b' ↦
              (Finset.univ.filter
                  (fun b : Submodule F V ↦
                    b ≤ b' ∧ Module.finrank F b = Module.finrank F w + d ∧ w ≤ b)).sigma
                (fun b ↦ Finset.univ.filter (fun v : V ↦ v ∈ b' ∧ v ∉ b)))).card =
            (Finset.univ.filter
              (fun b' : Submodule F V ↦
                Module.finrank F b' = Module.finrank F w + (d + 1) ∧ b' ⊓ a = w)).card *
              (qBinom (Fintype.card F) (d + 1) d *
                (Fintype.card F ^ (Module.finrank F w + d + 1) -
                  Fintype.card F ^ (Module.finrank F w + d))) := by
        rw [Finset.card_sigma, ← smul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun b' hb' ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb'
        have hwb' : w ≤ b' := hb'.2 ▸ inf_le_left
        have hdim_w' : Module.finrank F (w.comap b'.subtype) = Module.finrank F w :=
          (comapSubtypeEquivOfLe hwb').finrank_eq
        rw [card_sigma_mem_and_notMem_eq_mul w b' hb'.1,
          card_le_and_finrank_eq_and_le_eq_card_comap w b' hwb' (Module.finrank F w + d),
          ← hdim_w', ih (w.comap b'.subtype) (w.comap b'.subtype) le_rfl, hdim_w', hb'.1,
          Nat.sub_self, zero_mul, pow_zero, mul_one, Nat.add_sub_cancel_left]
      rw [hrhs, ← qBinom_subspace_step_eq (finrank_mono hwa) hmd] at hbij
      rw [Finset.filter_congr_decidable] at hbij ⊢
      have hpos : 0 < qBinom (Fintype.card F) (d + 1) d *
          (Fintype.card F ^ (Module.finrank F w + d + 1) -
            Fintype.card F ^ (Module.finrank F w + d)) :=
        Nat.mul_pos (Nat.qBinom_pos _ (Nat.le_succ d))
          (Nat.sub_pos_of_lt (Nat.pow_lt_pow_right Fintype.one_lt_card (Nat.lt_succ_self _)))
      exact Nat.eq_of_mul_eq_mul_right hpos hbij.symm
    · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun b _ ⟨hb1, hb2⟩ ↦
        absurd (Submodule.finrank_le (b ⊔ a))
          (by rw [finrank_sup_eq_of_inf_eq hwa hb1 hb2]; omega)),
        qBinom_eq_zero_of_lt _ (by omega), zero_mul]

/-- The number of $k$-dimensional subspaces of a finite left vector space $V$ over a finite
division ring $F$ of cardinality $q = |F|$ is the Gaussian $q$-binomial coefficient
$\binom{\dim_F V}{k}_q$. -/
theorem card_finrank_eq (k : ℕ)
    [DecidablePred fun b : Submodule F V ↦ Module.finrank F b = k] :
    (Finset.univ.filter (fun b : Submodule F V ↦ Module.finrank F b = k)).card =
      qBinom (Fintype.card F) (Module.finrank F V) k := by
  classical
  rw [Finset.filter_congr_decidable]
  have h := card_finrank_eq_add_and_inf_eq (⊥ : Submodule F V) (⊥ : Submodule F V) le_rfl k
  simp only [finrank_bot, zero_add, inf_bot_eq, and_true, Nat.sub_zero, zero_mul, pow_zero,
    mul_one] at h
  exact h

/-- Let $a \le V$ be a subspace of a finite left vector space $V$ over a finite division ring $F$
of cardinality $q = |F|$. For every $h \in \mathbb{N}$, the number of $h$-dimensional subspaces
$w \le a$ is $\binom{\dim_F a}{h}_q$. -/
theorem card_le_and_finrank_eq (a : Submodule F V) (h : ℕ)
    [DecidablePred fun w : Submodule F V ↦ w ≤ a ∧ Module.finrank F w = h] :
    (Finset.univ.filter (fun w : Submodule F V ↦ w ≤ a ∧ Module.finrank F w = h)).card =
      qBinom (Fintype.card F) (Module.finrank F a) h := by
  classical
  rw [Finset.filter_congr_decidable]
  have heq :
      Finset.univ.filter (fun w : Submodule F V ↦ w ≤ a ∧ Module.finrank F w = h) =
        Finset.univ.filter
          (fun w : Submodule F V ↦ w ≤ a ∧ Module.finrank F w = h ∧ (⊥ : Submodule F V) ≤ w) := by
    ext w
    simp
  rw [heq, card_le_and_finrank_eq_and_le_eq_card_comap ⊥ a bot_le h]
  have heq2 :
      Finset.univ.filter
        (fun u : Submodule F a ↦
          Module.finrank F u = h ∧ u ⊓ (⊥ : Submodule F V).comap a.subtype =
            (⊥ : Submodule F V).comap a.subtype) =
        Finset.univ.filter (fun u : Submodule F a ↦ Module.finrank F u = h) := by
    ext u
    simp
  rw [heq2, card_finrank_eq]

/-- In any order interval $[u, a]$ of subspaces of a finite left vector space $V$ over a finite
division ring $F$ of cardinality $q = |F|$, the number of subspaces $b$ satisfying $u \le b \le a$
and $\dim_F b = \dim_F u + d$ is $\binom{\dim_F a - \dim_F u}{d}_q$. -/
theorem card_le_and_le_and_finrank_eq {u a : Submodule F V} (hua : u ≤ a) (d : ℕ)
    [DecidablePred fun b : Submodule F V ↦
      u ≤ b ∧ b ≤ a ∧ Module.finrank F b = Module.finrank F u + d] :
    (Finset.univ.filter
      (fun b : Submodule F V ↦ u ≤ b ∧ b ≤ a ∧ Module.finrank F b = Module.finrank F u + d)).card =
      qBinom (Fintype.card F) (Module.finrank F a - Module.finrank F u) d := by
  classical
  rw [Finset.filter_congr_decidable]
  have heq :
      Finset.univ.filter
        (fun b : Submodule F V ↦ u ≤ b ∧ b ≤ a ∧ Module.finrank F b = Module.finrank F u + d) =
        Finset.univ.filter
          (fun b : Submodule F V ↦
            b ≤ a ∧ Module.finrank F b = Module.finrank F u + d ∧ u ≤ b) := by
    ext b
    simp [and_comm, and_left_comm]
  rw [heq, card_le_and_finrank_eq_and_le_eq_card_comap u a hua (Module.finrank F u + d)]
  have hdim_u : Module.finrank F (u.comap a.subtype) = Module.finrank F u :=
    (comapSubtypeEquivOfLe hua).finrank_eq
  rw [← hdim_u, card_finrank_eq_add_and_inf_eq (u.comap a.subtype) (u.comap a.subtype) le_rfl d,
    hdim_u, Nat.sub_self, zero_mul, pow_zero, mul_one]

/-- **Subspace Intersection Counting Theorem**: for a subspace $a \le V$ in a finite left vector
space $V$ over a finite division ring $F$ of cardinality $q = |F|$, and for any $h, k \in
\mathbb{N}$ with $h \le k$, the number of $k$-dimensional subspaces $b \le V$ whose intersection
$b \sqcap a$ has dimension $h$ is
$\binom{\dim_F a}{h}_q \binom{\dim_F V - \dim_F a}{k - h}_q q^{(\dim_F a - h)(k - h)}$. -/
theorem card_finrank_eq_and_finrank_inf_eq (a : Submodule F V) {h k : ℕ} (hhk : h ≤ k)
    [DecidablePred fun b : Submodule F V ↦
      Module.finrank F b = k ∧ Module.finrank F ↥(b ⊓ a) = h] :
    (Finset.univ.filter
      (fun b : Submodule F V ↦ Module.finrank F b = k ∧ Module.finrank F ↥(b ⊓ a) = h)).card =
      qBinom (Fintype.card F) (Module.finrank F a) h *
        qBinom (Fintype.card F) (Module.finrank F V - Module.finrank F a) (k - h) *
        Fintype.card F ^ ((Module.finrank F a - h) * (k - h)) := by
  classical
  rw [Finset.filter_congr_decidable]
  rcases le_or_gt h (Module.finrank F a) with hha | hgt
  · have hpart :
        Finset.univ.filter
          (fun b : Submodule F V ↦ Module.finrank F b = k ∧ Module.finrank F ↥(b ⊓ a) = h) =
          (Finset.univ.filter (fun w : Submodule F V ↦ w ≤ a ∧ Module.finrank F w = h)).biUnion
            (fun w ↦ Finset.univ.filter
              (fun b : Submodule F V ↦ Module.finrank F b = Module.finrank F w + (k - h) ∧
                b ⊓ a = w)) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      refine ⟨fun ⟨hbk, hbah⟩ ↦ ⟨b ⊓ a, ⟨inf_le_right, hbah⟩, by omega, rfl⟩, ?_⟩
      rintro ⟨w, ⟨_, hwh⟩, hbk, rfl⟩
      exact ⟨by omega, hwh⟩
    have hdisj :
        ((Finset.univ.filter (fun w : Submodule F V ↦ w ≤ a ∧ Module.finrank F w = h)) :
          Set (Submodule F V)).PairwiseDisjoint
          (fun w ↦ Finset.univ.filter
            (fun b : Submodule F V ↦ Module.finrank F b = Module.finrank F w + (k - h) ∧
              b ⊓ a = w)) := by
      intro w₁ _ w₂ _ hne
      refine Finset.disjoint_left.mpr fun b hb₁ hb₂ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
      exact hne (hb₁.2.symm.trans hb₂.2)
    apply Nat.eq_of_mul_eq_mul_right
      (Nat.pow_pos Fintype.card_pos : 0 < Fintype.card F ^ (h * (k - h)))
    rw [hpart, Finset.card_biUnion hdisj, Finset.sum_mul]
    have hsum :
        ∑ w ∈ Finset.univ.filter (fun w : Submodule F V ↦ w ≤ a ∧ Module.finrank F w = h),
          (Finset.univ.filter
            (fun b : Submodule F V ↦ Module.finrank F b = Module.finrank F w + (k - h) ∧
              b ⊓ a = w)).card * Fintype.card F ^ (h * (k - h)) =
          ∑ w ∈ Finset.univ.filter (fun w : Submodule F V ↦ w ≤ a ∧ Module.finrank F w = h),
            (qBinom (Fintype.card F) (Module.finrank F V - Module.finrank F a) (k - h) *
              Fintype.card F ^ (Module.finrank F a * (k - h))) := by
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rw [card_finrank_eq_add_and_inf_eq a w hw.1 (k - h), hw.2, mul_assoc, ← pow_add, ← add_mul,
        Nat.sub_add_cancel (hw.2 ▸ finrank_mono hw.1)]
    rw [hsum, Finset.sum_const, smul_eq_mul, card_le_and_finrank_eq, mul_assoc (_ * _),
      ← pow_add, ← add_mul, Nat.sub_add_cancel hha, ← mul_assoc]
  · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun b _ ⟨_, hbah⟩ ↦
      absurd (finrank_mono (inf_le_right : b ⊓ a ≤ a)) (by omega)),
      qBinom_eq_zero_of_lt _ hgt, zero_mul, zero_mul]

end Submodule

end SubspaceCountingFintype

section SubspaceCountingNatCard

namespace Submodule

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

private lemma natCard_eq_of_forall_fintype (n : ℕ → ℕ) (p : Submodule F V → Prop)
    (hp : ∀ [Fintype F] [Fintype V] [DecidablePred p],
      (Finset.univ.filter p).card = n (Fintype.card F)) :
    Nat.card {b : Submodule F V // p b} = n (Nat.card F) := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype F
  cases nonempty_fintype V
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hp, Nat.card_eq_fintype_card]

/-- Over a finite division ring $F$ of cardinality $q = \mathrm{Nat.card}\, F$, for subspaces
$w \le a \le V$ of a finite-dimensional left vector space $V$ and $d \in \mathbb{N}$, the
`Nat.card` of subspaces $b \le V$ of dimension $\dim_F w + d$ satisfying $b \sqcap a = w$ is
$\binom{\dim_F V - \dim_F a}{d}_q q^{(\dim_F a - \dim_F w) d}$. -/
theorem natCard_finrank_eq_add_and_inf_eq (a w : Submodule F V) (hwa : w ≤ a) (d : ℕ) :
    Nat.card {b : Submodule F V // Module.finrank F b = Module.finrank F w + d ∧ b ⊓ a = w} =
      qBinom (Nat.card F) (Module.finrank F V - Module.finrank F a) d *
        Nat.card F ^ ((Module.finrank F a - Module.finrank F w) * d) :=
  natCard_eq_of_forall_fintype
    (fun q ↦ qBinom q (Module.finrank F V - Module.finrank F a) d *
      q ^ ((Module.finrank F a - Module.finrank F w) * d))
    _ fun [Fintype F] [Fintype V] [DecidablePred _] ↦ card_finrank_eq_add_and_inf_eq a w hwa d

/-- Over a finite division ring $F$ of cardinality $q = \mathrm{Nat.card}\, F$, the `Nat.card` of
$k$-dimensional subspaces of a finite-dimensional left vector space $V$ is
$\binom{\dim_F V}{k}_q$. -/
theorem natCard_finrank_eq (k : ℕ) :
    Nat.card {b : Submodule F V // Module.finrank F b = k} =
      qBinom (Nat.card F) (Module.finrank F V) k :=
  natCard_eq_of_forall_fintype (qBinom · (Module.finrank F V) k) _
    fun [Fintype F] [Fintype V] [DecidablePred _] ↦ card_finrank_eq k

/-- Over a finite division ring $F$ of cardinality $q = \mathrm{Nat.card}\, F$, for a subspace
$a \le V$ of a finite-dimensional left vector space $V$ and $h \in \mathbb{N}$, the `Nat.card` of
$h$-dimensional subspaces $w \le a$ is $\binom{\dim_F a}{h}_q$. -/
theorem natCard_le_and_finrank_eq (a : Submodule F V) (h : ℕ) :
    Nat.card {w : Submodule F V // w ≤ a ∧ Module.finrank F w = h} =
      qBinom (Nat.card F) (Module.finrank F a) h :=
  natCard_eq_of_forall_fintype (qBinom · (Module.finrank F a) h) _
    fun [Fintype F] [Fintype V] [DecidablePred _] ↦ card_le_and_finrank_eq a h

/-- Over a finite division ring $F$ of cardinality $q = \mathrm{Nat.card}\, F$, for nested
subspaces $u \le a \le V$ of a finite-dimensional left vector space $V$ and $d \in \mathbb{N}$, the
`Nat.card` of intermediate subspaces $u \le b \le a$ of dimension $\dim_F u + d$ is
$\binom{\dim_F a - \dim_F u}{d}_q$. -/
theorem natCard_le_and_le_and_finrank_eq {u a : Submodule F V} (hua : u ≤ a) (d : ℕ) :
    Nat.card
      {b : Submodule F V // u ≤ b ∧ b ≤ a ∧ Module.finrank F b = Module.finrank F u + d} =
      qBinom (Nat.card F) (Module.finrank F a - Module.finrank F u) d :=
  natCard_eq_of_forall_fintype (qBinom · (Module.finrank F a - Module.finrank F u) d) _
    fun [Fintype F] [Fintype V] [DecidablePred _] ↦ card_le_and_le_and_finrank_eq hua d

/-- Over a finite division ring $F$ of cardinality $q = \mathrm{Nat.card}\, F$, for a subspace
$a \le V$ of a finite-dimensional left vector space $V$ and $h, k \in \mathbb{N}$ with $h \le k$,
the `Nat.card` of $k$-dimensional subspaces $b \le V$ satisfying $\dim_F(b \sqcap a) = h$ is
$\binom{\dim_F a}{h}_q \binom{\dim_F V - \dim_F a}{k - h}_q q^{(\dim_F a - h)(k - h)}$. -/
theorem natCard_finrank_eq_and_finrank_inf_eq (a : Submodule F V) {h k : ℕ} (hhk : h ≤ k) :
    Nat.card {b : Submodule F V // Module.finrank F b = k ∧ Module.finrank F ↥(b ⊓ a) = h} =
      qBinom (Nat.card F) (Module.finrank F a) h *
        qBinom (Nat.card F) (Module.finrank F V - Module.finrank F a) (k - h) *
        Nat.card F ^ ((Module.finrank F a - h) * (k - h)) :=
  natCard_eq_of_forall_fintype
    (fun q ↦ qBinom q (Module.finrank F a) h *
      qBinom q (Module.finrank F V - Module.finrank F a) (k - h) *
      q ^ ((Module.finrank F a - h) * (k - h)))
    _ fun [Fintype F] [Fintype V] [DecidablePred _] ↦ card_finrank_eq_and_finrank_inf_eq a hhk

/-- **$q$-Vandermonde Subspace Partition Identity**: over a finite division ring $F$ of cardinality
$q = \mathrm{Nat.card}\, F$, for any subspace $a \le V$ of a finite-dimensional left vector space
$V$ and any $k \in \mathbb{N}$, partitioning the $k$-dimensional subspaces of $V$ according to the
dimension $h = \dim_F(b \sqcap a)$ of their intersection with $a$ yields
$\binom{\dim_F V}{k}_q = \sum_{h=0}^k \binom{\dim_F a}{h}_q
\binom{\dim_F V - \dim_F a}{k - h}_q q^{(\dim_F a - h)(k - h)}$. -/
theorem qBinom_eq_sum_finrank_inf (a : Submodule F V) (k : ℕ) :
    qBinom (Nat.card F) (Module.finrank F V) k =
      ∑ h ∈ Finset.range (k + 1),
        qBinom (Nat.card F) (Module.finrank F a) h *
          qBinom (Nat.card F) (Module.finrank F V - Module.finrank F a) (k - h) *
          Nat.card F ^ ((Module.finrank F a - h) * (k - h)) := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype F
  cases nonempty_fintype V
  classical
  rw [Nat.card_eq_fintype_card, ← card_finrank_eq (F := F) (V := V) k]
  have hpart :
      Finset.univ.filter (fun b : Submodule F V ↦ Module.finrank F b = k) =
        (Finset.range (k + 1)).biUnion
          (fun h ↦ Finset.univ.filter
            (fun b : Submodule F V ↦ Module.finrank F b = k ∧ Module.finrank F ↥(b ⊓ a) = h)) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
    refine ⟨fun hbk ↦ ⟨Module.finrank F ↥(b ⊓ a), ?_, hbk, rfl⟩, fun ⟨_, _, hbk, _⟩ ↦ hbk⟩
    have hle : Module.finrank F ↥(b ⊓ a) ≤ Module.finrank F b := finrank_mono inf_le_left
    omega
  have hdisj :
      (↑(Finset.range (k + 1)) : Set ℕ).PairwiseDisjoint
        (fun h ↦ Finset.univ.filter
          (fun b : Submodule F V ↦ Module.finrank F b = k ∧ Module.finrank F ↥(b ⊓ a) = h)) := by
    intro h₁ _ h₂ _ hne
    refine Finset.disjoint_left.mpr fun b hb₁ hb₂ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
    exact hne (hb₁.2.symm.trans hb₂.2)
  rw [hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hh
  exact card_finrank_eq_and_finrank_inf_eq a hh

end Submodule

end SubspaceCountingNatCard

section SubspaceWitnesses

namespace Submodule

/-- Concrete geometric witness over $\mathbb{F}_2$: the number of $1$-dimensional subspaces (lines,
i.e., points of the Fano plane) in $\mathbb{F}_2^3$ is $7$. -/
theorem natCard_finrank_one_zmod_two_fin_three :
    Nat.card {b : Submodule (ZMod 2) (Fin 3 → ZMod 2) // Module.finrank (ZMod 2) b = 1} = 7 := by
  rw [natCard_finrank_eq (F := ZMod 2) (V := Fin 3 → ZMod 2) 1, Nat.card_zmod,
    Module.finrank_fin_fun]
  exact qBinom_two_three_one

/-- Concrete geometric witness over $\mathbb{F}_2$: the number of $2$-dimensional subspaces (planes,
i.e., lines of the Fano plane) in $\mathbb{F}_2^3$ is $7$. -/
theorem natCard_finrank_two_zmod_two_fin_three :
    Nat.card {b : Submodule (ZMod 2) (Fin 3 → ZMod 2) // Module.finrank (ZMod 2) b = 2} = 7 := by
  rw [natCard_finrank_eq (F := ZMod 2) (V := Fin 3 → ZMod 2) 2, Nat.card_zmod,
    Module.finrank_fin_fun]
  exact (qBinom_symm (2 : ℕ) (by decide : 1 ≤ 3)).trans qBinom_two_three_one

end Submodule

end SubspaceWitnesses
