module

public import PaperLib.Combinatorics.SimpleGraph.LocalAction.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases

/-!
# Graph-Restrictive Permutation Groups and Exponential Graph Growth

Formalization of graph-restrictive permutation groups (`Equiv.Perm.IsGraphRestrictive`) and
exponential graph growth (`Equiv.Perm.HasExponentialGraphGrowth`, Potočnik–Spiga–Verret 2015 /
Mitrović–Verret 2025), together with universe-polymorphic elimination and construction criteria and
unconditional low-degree benchmarks ($\le 2$, including sharp bound $2$ on $\mathrm{Sym}(2)$).

## Main declarations

- **Graph-restrictive groups**:
  `Equiv.Perm.IsGraphRestrictive`, `Equiv.Perm.isGraphRestrictive_iff_forall_finite`,
  `Equiv.Perm.IsGraphRestrictive.bound`, `Equiv.Perm.IsGraphRestrictive.natCard_stabilizer_le`,
  `Equiv.Perm.IsPermIso.isGraphRestrictive_iff`.
- **Exponential graph growth & unbounded-family criteria**:
  `Equiv.Perm.HasExponentialGraphGrowth`, `Equiv.Perm.hasExponentialGraphGrowth_iff_pow`,
  `Equiv.Perm.IsPermIso.hasExponentialGraphGrowth_iff`,
  `Equiv.Perm.HasExponentialGraphGrowth.not_isGraphRestrictive`,
  `Equiv.Perm.hasExponentialGraphGrowth_of_forall_ge_rpow`,
  `Equiv.Perm.hasExponentialGraphGrowth_of_forall_ge`.
- **Unconditional low-degree benchmarks & sharpness**:
  `SimpleGraph.IsLocallyPerm.stabilizer_eq_bot_of_subsingleton`,
  `SimpleGraph.IsLocallyPerm.natCard_stabilizer_eq_one_of_subsingleton`,
  `Equiv.Perm.isGraphRestrictive_of_subsingleton`,
  `Equiv.Perm.not_hasExponentialGraphGrowth_of_subsingleton`,
  `Equiv.Perm.isGraphRestrictive_of_isEmpty`,
  `Equiv.Perm.not_hasExponentialGraphGrowth_of_isEmpty`,
  `SimpleGraph.IsLocallyPerm.toInducedPermGroup_bijective_of_natCard_le_two`,
  `SimpleGraph.IsLocallyPerm.natCard_stabilizer_eq_natCard_of_natCard_le_two`,
  `Equiv.Perm.isGraphRestrictive_of_natCard_le_two`,
  `Equiv.Perm.not_hasExponentialGraphGrowth_of_natCard_le_two`,
  `Equiv.Perm.isGraphRestrictive_top_fin_two`,
  `Equiv.Perm.not_hasExponentialGraphGrowth_top_fin_two`,
  `SimpleGraph.isLocallyPerm_top_fin_three`,
  `SimpleGraph.natCard_stabilizer_top_fin_three`.

## References

* Đorđe Mitrović, Gabriel Verret, *On transitive permutation groups with exponential graph
  growth*, arXiv:2508.12588 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Graph-Restrictive Permutation Groups -/

namespace Equiv.Perm

section GraphRestrictive

universe u

variable {Ω Ω' : Type*}

/-- A permutation group $L \le \mathrm{Perm}(\Omega)$ is **graph-restrictive** if there exists a
constant $C \in \mathbb{N}$ bounding the vertex-stabilizer order $|G_v| \le C$ across all finite
locally-$L$ graph-group pairs $(\Gamma, G)$. -/
def IsGraphRestrictive (L : Subgroup (Equiv.Perm Ω)) : Prop :=
  ∃ C : ℕ, ∀ (V : Type) [Fintype V] (Γ : SimpleGraph V) (G : Subgroup (Γ ≃g Γ)),
    Γ.IsLocallyPerm G L → ∀ v : V, Nat.card (MulAction.stabilizer G v) ≤ C

/-- Definitional expansion of `Equiv.Perm.IsGraphRestrictive`. -/
lemma isGraphRestrictive_def (L : Subgroup (Equiv.Perm Ω)) :
    IsGraphRestrictive L =
      (∃ C : ℕ, ∀ (V : Type) [Fintype V] (Γ : SimpleGraph V) (G : Subgroup (Γ ≃g Γ)),
        Γ.IsLocallyPerm G L → ∀ v : V, Nat.card (MulAction.stabilizer G v) ≤ C) :=
  rfl

/-- Characterization unfolding `Equiv.Perm.IsGraphRestrictive`. -/
@[simp, grind =]
lemma isGraphRestrictive_iff {L : Subgroup (Equiv.Perm Ω)} :
    IsGraphRestrictive L ↔
      ∃ C : ℕ, ∀ (V : Type) [Fintype V] (Γ : SimpleGraph V) (G : Subgroup (Γ ≃g Γ)),
        Γ.IsLocallyPerm G L → ∀ v : V, Nat.card (MulAction.stabilizer G v) ≤ C :=
  Iff.rfl

/-- Universe-polymorphic characterization of `Equiv.Perm.IsGraphRestrictive` over arbitrary
`[Finite V]` vertex carriers in `Type u`. -/
theorem isGraphRestrictive_iff_forall_finite {L : Subgroup (Equiv.Perm Ω)} :
    IsGraphRestrictive L ↔
      ∃ C : ℕ, ∀ (V : Type u) [Finite V] (Γ : SimpleGraph V) (G : Subgroup (Γ ≃g Γ)),
        Γ.IsLocallyPerm G L → ∀ v : V, Nat.card (MulAction.stabilizer G v) ≤ C := by
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun V _ Γ G hΓ v ↦ ?_⟩, fun ⟨C, hC⟩ ↦ ⟨C, fun V _ Γ G hΓ v ↦ ?_⟩⟩
  · let eV : V ≃ Fin (Nat.card V) := Finite.equivFin V
    let e : Γ ≃g Γ.map eV.toEmbedding := SimpleGraph.Iso.map eV Γ
    have hΓ' : (Γ.map eV.toEmbedding).IsLocallyPerm (G.map e.autCongr.toMonoidHom) L :=
      (e.isLocallyPerm_map_autCongr_iff G L).mpr hΓ
    rw [← e.natCard_stabilizer_map_autCongr G v]
    exact hC (Fin (Nat.card V)) (Γ.map eV.toEmbedding) (G.map e.autCongr.toMonoidHom) hΓ' (e v)
  · let eV : V ≃ ULift.{u} V := Equiv.ulift.symm
    let e : Γ ≃g Γ.map eV.toEmbedding := SimpleGraph.Iso.map eV Γ
    have hΓ' : (Γ.map eV.toEmbedding).IsLocallyPerm (G.map e.autCongr.toMonoidHom) L :=
      (e.isLocallyPerm_map_autCongr_iff G L).mpr hΓ
    rw [← e.natCard_stabilizer_map_autCongr G v]
    exact hC (ULift.{u} V) (Γ.map eV.toEmbedding) (G.map e.autCongr.toMonoidHom) hΓ' (e v)

/-- Chosen stabilizer-order upper bound for a graph-restrictive permutation group $L$. -/
noncomputable def IsGraphRestrictive.bound {L : Subgroup (Equiv.Perm Ω)}
    (h : IsGraphRestrictive L) : ℕ :=
  h.choose

/-- Elimination of `Equiv.Perm.IsGraphRestrictive` on an arbitrary finite vertex type
`V : Type u`. -/
theorem IsGraphRestrictive.natCard_stabilizer_le {L : Subgroup (Equiv.Perm Ω)}
    (h : IsGraphRestrictive L) {V : Type u} [Finite V] {Γ : SimpleGraph V}
    {G : Subgroup (Γ ≃g Γ)} (hΓ : Γ.IsLocallyPerm G L) (v : V) :
    Nat.card (MulAction.stabilizer G v) ≤ h.bound := by
  let eV : V ≃ Fin (Nat.card V) := Finite.equivFin V
  let e : Γ ≃g Γ.map eV.toEmbedding := SimpleGraph.Iso.map eV Γ
  have hΓ' : (Γ.map eV.toEmbedding).IsLocallyPerm (G.map e.autCongr.toMonoidHom) L :=
    (e.isLocallyPerm_map_autCongr_iff G L).mpr hΓ
  rw [← e.natCard_stabilizer_map_autCongr G v]
  exact h.choose_spec (Fin (Nat.card V)) (Γ.map eV.toEmbedding) (G.map e.autCongr.toMonoidHom)
    hΓ' (e v)

/-- Permutation isomorphism preserves `Equiv.Perm.IsGraphRestrictive`. -/
theorem IsPermIso.isGraphRestrictive_iff {L₁ : Subgroup (Equiv.Perm Ω)}
    {L₂ : Subgroup (Equiv.Perm Ω')} (h : IsPermIso L₁ L₂) :
    IsGraphRestrictive L₁ ↔ IsGraphRestrictive L₂ := by
  simp only [Equiv.Perm.isGraphRestrictive_iff, SimpleGraph.IsLocallyPerm.congr_permIso h]

end GraphRestrictive

/-! ### 2. Exponential Graph Growth and Unbounded-Family Criteria -/

section ExponentialGrowth

universe u

variable {Ω Ω' : Type*}

/-- A permutation group $L \le \mathrm{Perm}(\Omega)$ has **exponential graph growth**
(Potočnik–Spiga–Verret 2015; Mitrović–Verret 2025) if there exist a sequence of finite locally-$L$
pairs $\{(\Gamma_n, G_n)\}_{n \in \mathbb{N}}$ with $|V(\Gamma_n)| \to \infty$ and a real constant
$c > 1$ such that $|(G_n)_v| \ge c^{|V(\Gamma_n)|}$ for all $n \in \mathbb{N}$ and
$v \in V(\Gamma_n)$. -/
def HasExponentialGraphGrowth (L : Subgroup (Equiv.Perm Ω)) : Prop :=
  ∃ (V : ℕ → Type) (_ : ∀ n, Fintype (V n)) (Γ : ∀ n, SimpleGraph (V n))
    (G : ∀ n, Subgroup (Γ n ≃g Γ n)) (c : ℝ),
    1 < c ∧
    (∀ n, (Γ n).IsLocallyPerm (G n) L) ∧
    Filter.Tendsto (fun n ↦ Fintype.card (V n)) Filter.atTop Filter.atTop ∧
    ∀ (n : ℕ) (v : V n),
      c ^ (Fintype.card (V n) : ℝ) ≤ (Nat.card (MulAction.stabilizer (G n) v) : ℝ)

/-- Definitional expansion of `Equiv.Perm.HasExponentialGraphGrowth`. -/
lemma hasExponentialGraphGrowth_def (L : Subgroup (Equiv.Perm Ω)) :
    HasExponentialGraphGrowth L =
      (∃ (V : ℕ → Type) (_ : ∀ n, Fintype (V n)) (Γ : ∀ n, SimpleGraph (V n))
        (G : ∀ n, Subgroup (Γ n ≃g Γ n)) (c : ℝ),
        1 < c ∧
        (∀ n, (Γ n).IsLocallyPerm (G n) L) ∧
        Filter.Tendsto (fun n ↦ Fintype.card (V n)) Filter.atTop Filter.atTop ∧
        ∀ (n : ℕ) (v : V n),
          c ^ (Fintype.card (V n) : ℝ) ≤ (Nat.card (MulAction.stabilizer (G n) v) : ℝ)) :=
  rfl

/-- Characterization unfolding `Equiv.Perm.HasExponentialGraphGrowth`. -/
@[simp, grind =]
lemma hasExponentialGraphGrowth_iff {L : Subgroup (Equiv.Perm Ω)} :
    HasExponentialGraphGrowth L ↔
      ∃ (V : ℕ → Type) (_ : ∀ n, Fintype (V n)) (Γ : ∀ n, SimpleGraph (V n))
        (G : ∀ n, Subgroup (Γ n ≃g Γ n)) (c : ℝ),
        1 < c ∧
        (∀ n, (Γ n).IsLocallyPerm (G n) L) ∧
        Filter.Tendsto (fun n ↦ Fintype.card (V n)) Filter.atTop Filter.atTop ∧
        ∀ (n : ℕ) (v : V n),
          c ^ (Fintype.card (V n) : ℝ) ≤ (Nat.card (MulAction.stabilizer (G n) v) : ℝ) :=
  Iff.rfl

/-- Natural-power reformulation of `Equiv.Perm.HasExponentialGraphGrowth` replacing
`c ^ (Fintype.card (V n) : ℝ)` by `c ^ Fintype.card (V n)`. -/
theorem hasExponentialGraphGrowth_iff_pow {L : Subgroup (Equiv.Perm Ω)} :
    HasExponentialGraphGrowth L ↔
      ∃ (V : ℕ → Type) (_ : ∀ n, Fintype (V n)) (Γ : ∀ n, SimpleGraph (V n))
        (G : ∀ n, Subgroup (Γ n ≃g Γ n)) (c : ℝ),
        1 < c ∧
        (∀ n, (Γ n).IsLocallyPerm (G n) L) ∧
        Filter.Tendsto (fun n ↦ Fintype.card (V n)) Filter.atTop Filter.atTop ∧
        ∀ (n : ℕ) (v : V n),
          c ^ Fintype.card (V n) ≤ (Nat.card (MulAction.stabilizer (G n) v) : ℝ) := by
  rw [hasExponentialGraphGrowth_iff]
  refine exists_congr fun V ↦ exists_congr fun _ ↦ exists_congr fun Γ ↦
    exists_congr fun G ↦ exists_congr fun c ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp_rw [Real.rpow_natCast]

/-- Permutation isomorphism preserves `Equiv.Perm.HasExponentialGraphGrowth`. -/
theorem IsPermIso.hasExponentialGraphGrowth_iff {L₁ : Subgroup (Equiv.Perm Ω)}
    {L₂ : Subgroup (Equiv.Perm Ω')} (h : IsPermIso L₁ L₂) :
    HasExponentialGraphGrowth L₁ ↔ HasExponentialGraphGrowth L₂ := by
  simp only [Equiv.Perm.hasExponentialGraphGrowth_iff, SimpleGraph.IsLocallyPerm.congr_permIso h]

/-- No permutation group with exponential graph growth is graph-restrictive. -/
theorem HasExponentialGraphGrowth.not_isGraphRestrictive {L : Subgroup (Equiv.Perm Ω)}
    (h : HasExponentialGraphGrowth L) : ¬ IsGraphRestrictive L := by
  obtain ⟨V, _, Γ, G, c, hc1, hloc, htend, hgrow⟩ := hasExponentialGraphGrowth_iff_pow.mp h
  rintro ⟨C, hC⟩
  have hpow : Filter.Tendsto (fun n ↦ c ^ Fintype.card (V n)) Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hc1).comp htend
  obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp hpow ((C : ℝ) + 1)).exists
  obtain ⟨v⟩ := (hloc n).connected.nonempty
  have hle : (Nat.card (MulAction.stabilizer (G n) v) : ℝ) ≤ (C : ℝ) := by
    exact_mod_cast hC (V n) (Γ n) (G n) (hloc n) v
  linarith [hgrow n v]

/-- Universe-polymorphic unbounded-family criterion for `HasExponentialGraphGrowth` with base
$c > 1$: it suffices to construct arbitrarily large finite locally-$L$ pairs in `Type u` with at
least one vertex $w$ satisfying $c^{|V|} \le |G_w|$. -/
theorem hasExponentialGraphGrowth_of_forall_ge_rpow {L : Subgroup (Equiv.Perm Ω)} {c : ℝ}
    (hc : 1 < c)
    (h : ∀ M : ℕ, ∃ (V : Type u) (_ : Finite V) (Γ : SimpleGraph V) (G : Subgroup (Γ ≃g Γ)),
      Γ.IsLocallyPerm G L ∧ M ≤ Nat.card V ∧
      ∃ w : V, c ^ (Nat.card V : ℝ) ≤ (Nat.card (MulAction.stabilizer G w) : ℝ)) :
    HasExponentialGraphGrowth L := by
  choose V_raw hFin_raw Γ_raw G_raw hG using h
  let m : ℕ → ℕ := fun n ↦ @Nat.card (V_raw n)
  let eV : ∀ n, V_raw n ≃ Fin (m n) := fun n ↦ @Finite.equivFin (V_raw n) (hFin_raw n)
  let Γ' : ∀ n, SimpleGraph (Fin (m n)) := fun n ↦ (Γ_raw n).map (eV n).toEmbedding
  let eIso : ∀ n, Γ_raw n ≃g Γ' n := fun n ↦ SimpleGraph.Iso.map (eV n) (Γ_raw n)
  let G' : ∀ n, Subgroup (Γ' n ≃g Γ' n) :=
    fun n ↦ (G_raw n).map (eIso n).autCongr.toMonoidHom
  refine ⟨fun n ↦ Fin (m n), fun n ↦ inferInstance, Γ', G', c, hc, fun n ↦ ?_, ?_, fun n v ↦ ?_⟩
  · exact ((eIso n).isLocallyPerm_map_autCongr_iff (G_raw n) L).mpr (hG n).1
  · refine Filter.tendsto_atTop_mono (fun n ↦ ?_) Filter.tendsto_id
    rw [Fintype.card_fin]
    exact (hG n).2.1
  · obtain ⟨w, hw⟩ := (hG n).2.2
    have hLoc' : (Γ' n).IsLocallyPerm (G' n) L :=
      ((eIso n).isLocallyPerm_map_autCongr_iff (G_raw n) L).mpr (hG n).1
    have := hLoc'.isPretransitive
    have hcard_eq : Nat.card (MulAction.stabilizer (G' n) v) =
        Nat.card (MulAction.stabilizer (G_raw n) w) :=
      (MulAction.natCard_stabilizer_eq_of_isPretransitive v (eIso n w)).trans
        ((eIso n).natCard_stabilizer_map_autCongr (G_raw n) w)
    simpa only [Fintype.card_fin, hcard_eq] using hw

/-- **Universe-polymorphic shifted-exponent criterion for `HasExponentialGraphGrowth`**: if $b > 1$,
$k \ge 1$, and for every $M \in \mathbb{N}$ there exists a finite locally-$L$ pair $(\Gamma, G)$ on
$V : \mathrm{Type}\, u$ with $|V| \ge M$ and a vertex $w \in V$ satisfying
$b^{|V| / k - 1} \le |G_w|$, then $L$ has exponential graph growth. -/
theorem hasExponentialGraphGrowth_of_forall_ge {L : Subgroup (Equiv.Perm Ω)} {b : ℝ} {k : ℕ}
    (hb : 1 < b) (hk : 1 ≤ k)
    (h : ∀ M : ℕ, ∃ (V : Type u) (_ : Finite V) (Γ : SimpleGraph V) (G : Subgroup (Γ ≃g Γ)),
      Γ.IsLocallyPerm G L ∧ M ≤ Nat.card V ∧
      ∃ w : V, b ^ ((Nat.card V : ℝ) / (k : ℝ) - 1) ≤ (Nat.card (MulAction.stabilizer G w) : ℝ)) :
    HasExponentialGraphGrowth L := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hb_nonneg : 0 ≤ b := by linarith
  let c : ℝ := b ^ ((1 : ℝ) / (2 * (k : ℝ)))
  have hc : 1 < c := Real.one_lt_rpow hb (by positivity)
  refine hasExponentialGraphGrowth_of_forall_ge_rpow hc fun M ↦ ?_
  obtain ⟨V, hFin, Γ, G, hLoc, hM, w, hw⟩ := h (max M (2 * k))
  refine ⟨V, hFin, Γ, G, hLoc, (le_max_left M (2 * k)).trans hM, w, ?_⟩
  have h2k : 2 * (k : ℝ) ≤ (Nat.card V : ℝ) := by
    exact_mod_cast (le_max_right M (2 * k)).trans hM
  have hexp_eq : c ^ (Nat.card V : ℝ) = b ^ ((Nat.card V : ℝ) / (2 * (k : ℝ))) := by
    rw [← Real.rpow_mul hb_nonneg, one_div_mul_eq_div]
  have hexp_le : (Nat.card V : ℝ) / (2 * (k : ℝ)) ≤ (Nat.card V : ℝ) / (k : ℝ) - 1 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))]
    have hcalc : ((Nat.card V : ℝ) / (k : ℝ) - 1) * (2 * (k : ℝ)) =
        2 * (Nat.card V : ℝ) - 2 * (k : ℝ) := by
      field_simp
    linarith
  exact (hexp_eq ▸ Real.rpow_le_rpow_of_exponent_le hb.le hexp_le).trans hw

end ExponentialGrowth

end Equiv.Perm

/-! ### 3. Unconditional Low-Degree Benchmarks ($\le 2$) and Sharpness on $K_3$ -/

namespace SimpleGraph

section LowDegree

variable {V Ω : Type*} {Γ : SimpleGraph V} {G : Subgroup (Γ ≃g Γ)}

/-- In any locally-$L$ pair $(\Gamma, G)$ where $\Omega$ is a subsingleton ($\le 1$ point), every
vertex stabilizer $G_v$ is trivial. -/
theorem IsLocallyPerm.stabilizer_eq_bot_of_subsingleton [Subsingleton Ω]
    {L : Subgroup (Equiv.Perm Ω)} (hΓ : Γ.IsLocallyPerm G L) (v : V) :
    MulAction.stabilizer G v = ⊥ := by
  have hsub : ∀ u : V, Subsingleton (Γ.neighborSet u) := fun u ↦ by
    obtain ⟨e⟩ := hΓ.isPermIso_localPermGroup u
    exact e.equiv.subsingleton
  have hwalk : ∀ {x y : V} {φ : Γ ≃g Γ}, Γ.Walk x y → φ x = x → φ y = y := by
    intro x y φ p
    induction p with
    | nil => exact id
    | @cons x y z hxy _ ih =>
      intro hx
      apply ih
      have := hsub x
      have h1 : Γ.Adj x (φ y) := by
        have hadj : Γ.Adj (φ x) (φ y) := φ.map_adj_iff.mpr hxy
        rwa [hx] at hadj
      exact congrArg Subtype.val (Subsingleton.elim (⟨φ y, h1⟩ : Γ.neighborSet x) ⟨y, hxy⟩)
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  apply RelIso.ext
  intro u
  obtain ⟨p⟩ := hΓ.connected.preconnected v u
  exact hwalk p hg

/-- In any locally-$L$ pair $(\Gamma, G)$ with `[Subsingleton Ω]`, every vertex stabilizer has
cardinality $1$. -/
theorem IsLocallyPerm.natCard_stabilizer_eq_one_of_subsingleton [Subsingleton Ω]
    {L : Subgroup (Equiv.Perm Ω)} (hΓ : Γ.IsLocallyPerm G L) (v : V) :
    Nat.card (MulAction.stabilizer G v) = 1 := by
  rw [hΓ.stabilizer_eq_bot_of_subsingleton v, Nat.card_unique]

/-- In any locally-$L$ pair $(\Gamma, G)$ with finite $\Omega$ of cardinality at most $2$, the
canonical local-action surjection $G_v \to^* G_v^{\Gamma(v)}$ is bijective (every automorphism in
$G_v$ acting trivially on $\Gamma(v)$ fixes the entire connected graph $\Gamma$). -/
theorem IsLocallyPerm.toInducedPermGroup_bijective_of_natCard_le_two [Finite Ω]
    (hΩ : Nat.card Ω ≤ 2) {L : Subgroup (Equiv.Perm Ω)} (hΓ : Γ.IsLocallyPerm G L) (v : V) :
    Function.Bijective
      (MulAction.toInducedPermGroup (MulAction.stabilizer G v) (Γ.neighborSet v)) := by
  refine ⟨?_, MulAction.toInducedPermGroup_surjective _ _⟩
  rw [← MonoidHom.ker_eq_bot_iff, MulAction.ker_toInducedPermGroup, eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  have hv : g.val.val v = v := g.property
  have hnbr_v : ∀ w : V, Γ.Adj v w → g.val.val w = w := fun w hvw ↦ by
    have hperm : MulAction.toPerm g = 1 := MonoidHom.mem_ker.mp hg
    exact congrArg Subtype.val (DFunLike.congr_fun hperm ⟨w, hvw⟩)
  have hstep : ∀ {x y : V}, Γ.Adj x y → g.val.val x = x → g.val.val y = y →
      ∀ z : V, Γ.Adj y z → g.val.val z = z := by
    intro x y hxy hx hy z hyz
    by_contra hz
    have hzx : z ≠ x := fun hEq ↦ hz (by rw [hEq, hx])
    let a : Γ.neighborSet y := ⟨x, hxy.symm⟩
    let b : Γ.neighborSet y := ⟨z, hyz⟩
    let c : Γ.neighborSet y := ⟨g.val.val z, by
      have hadj : Γ.Adj (g.val.val y) (g.val.val z) := g.val.val.map_adj_iff.mpr hyz
      rwa [Γ.mem_neighborSet, ← hy]⟩
    have hab : a ≠ b := fun hEq ↦ hzx (congrArg Subtype.val hEq).symm
    have hbc : b ≠ c := fun hEq ↦ hz (congrArg Subtype.val hEq).symm
    have hac : a ≠ c := fun hEq ↦ hzx (g.val.val.injective (by
      have hxc : x = g.val.val z := congrArg Subtype.val hEq
      rw [hx, hxc])).symm
    let emb : Fin 3 ↪ Γ.neighborSet y :=
      ⟨fun i ↦ match i with | 0 => a | 1 => b | 2 => c, fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all⟩
    obtain ⟨eLoc⟩ := hΓ.isPermIso_localPermGroup y
    have : Finite (Γ.neighborSet y) := Finite.of_equiv Ω eLoc.equiv.symm
    have hcard_nbr : Nat.card (Γ.neighborSet y) ≤ 2 :=
      (hΓ.natCard_neighborSet_eq y).trans_le hΩ
    have h3 : 3 ≤ Nat.card (Γ.neighborSet y) := by
      simpa only [Nat.card_fin] using Nat.card_le_card_of_injective emb emb.injective
    omega
  have hwalk : ∀ {x u : V}, Γ.Walk x u → g.val.val x = x → (∀ w, Γ.Adj x w → g.val.val w = w) →
      g.val.val u = u ∧ ∀ z, Γ.Adj u z → g.val.val z = z := by
    intro x u p
    induction p with
    | nil => exact fun hx hnbr ↦ ⟨hx, hnbr⟩
    | @cons x y u hxy _ ih =>
      intro hx hnbr
      have hy : g.val.val y = y := hnbr y hxy
      exact ih hy (hstep hxy hx hy)
  apply Subtype.ext
  apply Subtype.ext
  apply RelIso.ext
  intro u
  obtain ⟨p⟩ := hΓ.connected.preconnected v u
  exact (hwalk p hv hnbr_v).1

/-- In any locally-$L$ pair $(\Gamma, G)$ with finite $\Omega$ of cardinality at most $2$, every
vertex stabilizer has cardinality $|G_v| = |L|$. -/
theorem IsLocallyPerm.natCard_stabilizer_eq_natCard_of_natCard_le_two [Finite Ω]
    (hΩ : Nat.card Ω ≤ 2) {L : Subgroup (Equiv.Perm Ω)} (hΓ : Γ.IsLocallyPerm G L) (v : V) :
    Nat.card (MulAction.stabilizer G v) = Nat.card L := by
  have hbij := hΓ.toInducedPermGroup_bijective_of_natCard_le_two hΩ v
  calc
    Nat.card (MulAction.stabilizer G v)
      = Nat.card (Γ.localPermGroup G v) := Nat.card_congr (Equiv.ofBijective _ hbij)
    _ = Nat.card L := (hΓ.isPermIso_localPermGroup v).natCard_eq

/-- Positive inhabitation & sharpness witness: the triangle $K_3 = (\top : \mathrm{SimpleGraph}\,
(\mathrm{Fin}\, 3))$ with its full automorphism group $\top$ is locally $\mathrm{Sym}(2) = \top$. -/
theorem isLocallyPerm_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).IsLocallyPerm ⊤ (⊤ : Subgroup (Equiv.Perm (Fin 2))) := by
  rw [isLocallyPerm_iff_exists]
  refine ⟨(connected_iff _).mpr ⟨fun u v ↦ ?_, ⟨0⟩⟩, ⟨fun u v ↦ ?_⟩, ⟨0, ?_⟩⟩
  · rcases eq_or_ne u v with rfl | hne
    · exact Reachable.refl u
    · exact Adj.reachable hne
  · exact ⟨⟨Iso.completeGraph (Equiv.swap u v), Subgroup.mem_top _⟩, Equiv.swap_apply_left u v⟩
  · let e₀ : (⊤ : SimpleGraph (Fin 3)).neighborSet 0 ≃ Fin 2 :=
      { toFun w := if w.val = 1 then 0 else 1
        invFun i := if i = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩
        left_inv := fun ⟨w, hw⟩ ↦ by
          have h0w : (0 : Fin 3) ≠ w := hw
          fin_cases w <;> simp_all
        right_inv := fun i ↦ by fin_cases i <;> rfl }
    let ψ : MulAction.stabilizer
        (⊤ : Subgroup ((⊤ : SimpleGraph (Fin 3)) ≃g (⊤ : SimpleGraph (Fin 3)))) (0 : Fin 3) →
        (⊤ : Subgroup (Equiv.Perm (Fin 2))) :=
      fun s ↦ ⟨e₀.permCongr (MulAction.toPerm s), Subgroup.mem_top _⟩
    have hψ : Function.Surjective ψ := by
      rintro ⟨τ, _⟩
      by_cases hτ : τ 0 = 0
      · refine ⟨1, Subtype.ext (Equiv.ext fun i ↦ ?_)⟩
        have hτ1 : τ 1 = 1 := by
          have hinj : τ 1 ≠ τ 0 := τ.injective.ne (by decide)
          rw [hτ] at hinj
          have hi := (τ 1).isLt
          omega
        fin_cases i
        · exact hτ.symm
        · exact hτ1.symm
      · have hτ0 : τ 0 = 1 := by
          have hi := (τ 0).isLt
          omega
        have hτ1 : τ 1 = 0 := by
          have hinj : τ 1 ≠ τ 0 := τ.injective.ne (by decide)
          rw [hτ0] at hinj
          have hi := (τ 1).isLt
          omega
        let φ : (⊤ : SimpleGraph (Fin 3)) ≃g (⊤ : SimpleGraph (Fin 3)) :=
          Iso.completeGraph (Equiv.swap (1 : Fin 3) 2)
        have hφ0 : (⟨φ, Subgroup.mem_top φ⟩ :
            (⊤ : Subgroup ((⊤ : SimpleGraph (Fin 3)) ≃g (⊤ : SimpleGraph (Fin 3))))) •
            (0 : Fin 3) = 0 := by decide
        refine ⟨⟨⟨φ, Subgroup.mem_top φ⟩, hφ0⟩, Subtype.ext (Equiv.ext fun i ↦ ?_)⟩
        fin_cases i
        · exact hτ0.symm
        · exact hτ1.symm
    refine Equiv.Perm.IsPermIso.trans
      (Equiv.Perm.isPermIso_inducedPermGroup_of_surjective e₀ hψ fun s w ↦ ?_)
      ⟨by rw [MulAction.inducedPermGroup_subgroup_perm]; exact Equiv.Perm.PermIso.refl _⟩
    change e₀ (s • w) = (e₀.permCongr (MulAction.toPerm s)) (e₀ w)
    simp [Equiv.permCongr_apply]

/-- Sharpness of the degree-$2$ stabilizer bound $C = 2$: every vertex stabilizer of
$\mathrm{Aut}(K_3)$ has cardinality $2$. -/
theorem natCard_stabilizer_top_fin_three (v : Fin 3) :
    Nat.card (MulAction.stabilizer
      (⊤ : Subgroup ((⊤ : SimpleGraph (Fin 3)) ≃g (⊤ : SimpleGraph (Fin 3)))) v) = 2 := by
  rw [isLocallyPerm_top_fin_three.natCard_stabilizer_eq_natCard_of_natCard_le_two
    (by simp : Nat.card (Fin 2) ≤ 2) v]
  rw [Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card, Fintype.card_perm,
    Fintype.card_fin]
  rfl

end LowDegree

end SimpleGraph

namespace Equiv.Perm

section LowDegreeBenchmarks

variable {Ω : Type*}

/-- Every permutation group on a subsingleton domain ($\le 1$ point) is graph-restrictive (with
bound $C = 1$). -/
theorem isGraphRestrictive_of_subsingleton [Subsingleton Ω] (L : Subgroup (Equiv.Perm Ω)) :
    IsGraphRestrictive L :=
  ⟨1, fun _ _ _ _ hΓ v ↦ le_of_eq (hΓ.natCard_stabilizer_eq_one_of_subsingleton v)⟩

/-- No permutation group on a subsingleton domain has exponential graph growth. -/
theorem not_hasExponentialGraphGrowth_of_subsingleton [Subsingleton Ω]
    (L : Subgroup (Equiv.Perm Ω)) : ¬ HasExponentialGraphGrowth L :=
  fun h ↦ h.not_isGraphRestrictive (isGraphRestrictive_of_subsingleton L)

/-- Every permutation group on an empty domain is graph-restrictive. -/
theorem isGraphRestrictive_of_isEmpty [IsEmpty Ω] (L : Subgroup (Equiv.Perm Ω)) :
    IsGraphRestrictive L :=
  isGraphRestrictive_of_subsingleton L

/-- No permutation group on an empty domain has exponential graph growth. -/
theorem not_hasExponentialGraphGrowth_of_isEmpty [IsEmpty Ω] (L : Subgroup (Equiv.Perm Ω)) :
    ¬ HasExponentialGraphGrowth L :=
  not_hasExponentialGraphGrowth_of_subsingleton L

/-- Every permutation group $L \le \mathrm{Perm}(\Omega)$ on a finite domain of cardinality at most
$2$ is graph-restrictive (with exact stabilizer order $|G_v| = |L|$). -/
theorem isGraphRestrictive_of_natCard_le_two [Finite Ω] (hΩ : Nat.card Ω ≤ 2)
    (L : Subgroup (Equiv.Perm Ω)) : IsGraphRestrictive L :=
  ⟨Nat.card L, fun _ _ _ _ hΓ v ↦
    le_of_eq (hΓ.natCard_stabilizer_eq_natCard_of_natCard_le_two hΩ v)⟩

/-- No permutation group on a finite domain of cardinality at most $2$ has exponential graph
growth. -/
theorem not_hasExponentialGraphGrowth_of_natCard_le_two [Finite Ω] (hΩ : Nat.card Ω ≤ 2)
    (L : Subgroup (Equiv.Perm Ω)) : ¬ HasExponentialGraphGrowth L :=
  fun h ↦ h.not_isGraphRestrictive (isGraphRestrictive_of_natCard_le_two hΩ L)

/-- The full symmetric group $\mathrm{Sym}(2) = (\top : \mathrm{Subgroup}\,(\mathrm{Perm}\,
(\mathrm{Fin}\, 2)))$ is graph-restrictive (with sharp bound $2$). -/
theorem isGraphRestrictive_top_fin_two :
    IsGraphRestrictive (⊤ : Subgroup (Equiv.Perm (Fin 2))) :=
  isGraphRestrictive_of_natCard_le_two (by rw [Nat.card_fin]) ⊤

/-- The unique transitive permutation group $\mathrm{Sym}(2)$ of degree $2$ does not have
exponential graph growth (matching Degree $2$ of Mitrović–Verret Table 1). -/
theorem not_hasExponentialGraphGrowth_top_fin_two :
    ¬ HasExponentialGraphGrowth (⊤ : Subgroup (Equiv.Perm (Fin 2))) :=
  not_hasExponentialGraphGrowth_of_natCard_le_two (by rw [Nat.card_fin]) ⊤

end LowDegreeBenchmarks

end Equiv.Perm
