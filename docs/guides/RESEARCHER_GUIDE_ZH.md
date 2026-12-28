# VeriChem-PAO V3.7 研究者深度导读

> **面向读者：** 计算化学、化学信息学、自动反应网络（CRN）、图论与形式化验证（Lean 4）方向的研究者  
> **对应论文：** Wangchaohong Ke, *"Feedstock Identifiability and Verified Reachability of Poly-α-Olefin Carbon Skeletons"*（VeriChem-PAO V3.7，2026 年 12 月 28 日预投稿归档版）  
> **配套仓库：** `aaddbda/verichem-pao-lean`（Apache-2.0；主文 `paper_v3/VeriChem_PAO_V3.pdf`，21 页；SI `si_v3/VeriChem_PAO_V3_SI.pdf`，10 页）  
> **本科生通俗版：** [`UNDERGRAD_GUIDE_ZH.md`](UNDERGRAD_GUIDE_ZH.md)

---

## 1. 核心科学问题与学术定位

在加氢聚-α-烯烃（PAO，典型 IV 类合成润滑油基础油）的催化低聚反应网络中，分子图建模长期关注“生成了什么”和“物性如何预测”，却忽略了两个前置的离散可验证性问题：

1. **进料序列可辨识性（Feedstock Source Identifiability）：** 给定一个未标号的饱和烷烃碳骨架树 *G*（氢已饱和、无环、Δ(*G*) ≤ 4），在纯 1,2-插入规则下，我们最多能唯一反推出多少关于线性 α-烯烃单体投入顺序的信息？
2. **带证书的可达性与排除判定（Certified Reachability & Exclusion）：** 给定固定单体多重集 *F* = {*L<sub>j</sub>* : *L<sub>j</sub>* ≥ 4}（保留重数，*r* = |*F*|，*n* = Σ<sub>*j*</sub> *L<sub>j</sub>*）与明确声明的催化规则集 *R*，能否判定 *G* 是否可达，并为**肯定的 `YES`** 与**否定的 `NO`** 同时给出可独立重放、不信任搜索器实现（untrusted solver）的数学证书？

### 与相关形式化化学框架的定位差异

| 框架 | 抽象对象与规则 | 主要保证 / 证明对象 | 不可达排除证书？ | 进料序列可辨识？ |
| :--- | :--- | :--- | :--- | :--- |
| **`MØD`** (Andersen et al., 2016) | 带标号化学图、DPO 图重写、整数超流 | 网络展开算法与 ILP 路径优化 | 无机器核验排除证明 | 否 |
| **Gale–Lobski–Zanasi** (2023) | 分层 PROP / 串图（string diagrams） | 函子化合成路径与断键框架 | 无有限进料搜索证书 | 否 |
| **`MolLean`** (Li & Bian, 2026) | Lean 4 有状态分子编辑内核 + MCP 工具 | 单步/复合变换与价态检查的健全性 | 无低聚闭包与 `T1/T2/T4` 定理 | 否 |
| **`VeriChem-PAO V3.7`** (本工作) | 纯 `Std` Lean 4.36.0 碳树重写规则 (`M/W/W_adj/Q`) | **`T1–T4` 分类/分解定理 + 双入口显式双射核验** | **是**：短反证证书 + 闭集证书 | **是**：精确 `T1` 充要分类（原像 ≤ 2） |

> **关键边界声明（必须严格区分）：** 本工作中所有的 `NO`（不可达）判定都**严格相对于声明的规则集 *R* ∈ {M, W, W<sub>adj</sub>, Q} 与进料多重集 *F*** 成立，**绝不**等同于实验化学上不可能合成。

---

## 2. 冻结规则集 `v3.0-frozen` 的操作语义

在 `lean_v3/V3Rules.lean` 中，催化状态定义为六元组：

`s = (T, site, F_rem, r_used, R, closed)`

强守恒不变量为 `r_used + |F_rem| = |F|`，且目标树 *G* 为未标号、连通、无环、最大度 Δ(*G*) ≤ 4 的简单碳树：

| 规则集 | 初始操作 | 生长 / 迁移操作 | 关键活性位点与约束 |
| :--- | :--- | :--- | :--- |
| **`M`（纯 1,2-插入）** | `init12` (C<sub>0</sub>) | `insert12(L)` + 终态 `hydrogenate` | `insert12` 要求 *d*(`site`) = 1；无链行走 |
| **`W`（自由链行走）** | `init12` (C<sub>0</sub>) / `init21` (C<sub>1</sub>) | `insert12(L)`、`insert21(L)`、`chainWalk(u)` | 插入要求 *d*(`site`) ≤ 2；行走可跳至任意 *d*(*u*) ≤ 2 顶点 |
| **`W_adj`（邻接行走对照）** | 同 `W` | 同 `W` | `chainWalk(u)` 限制为与 `site` 相邻或原地空操作 (*u* = `site`) |
| **`Q`（受限模板偶联）** | 同 `W` | 新增 `coupleDimer(L1, L2)`、`coupleTrimer(L1, L2, L3)` | 仅允许通过根化模板 `mixedDimer` 与 `trimerQuatMacromonomer` 接入；`r_used = 1` 时要求 *d*(`site`) ≤ 2，否则 *d*(`site`) ≤ 3；禁止裸片段 `UntrustedV3Step.rawFragment` |

`W_adj` 作为消融对照组，用于量化“自由全局链行走”与“沿主链局部邻接迁移”在可达集合规模上的差异（见第 5 节 `D1`）。

---

## 3. 核心定理 `T1–T4` 与反例结构

### 3.1 `T1`：纯 1,2-插入下的精确进料可辨识性 (`V3TheoremT1.lean`, 43 定理)

- **核心定理 (`theorem_T1_iff`)：** 给定两条长度均 ≥ 4 的有序单体序列 `a :: b :: S` 与 `a' :: b' :: S'`，它们经 `M` 生成的氢化未标号碳树同构，**当且仅当**序列完全相同，或 `S' = S` 且仅发生**首对碳交换**：

```text
(a', b') = (b - 2, a + 2)
```

- **推论：**
  - `theorem_T1_preimage_le_two`：任意 `M` 可达树的有序单体原像数至多为 **2**。
  - `theorem_T1_unique_given_feedstock`：一旦固定进料多重集 *F*，生成序列严格唯一。
  - 不动点与双源见证：`fixed_point_4_6`（`[4, 6]` 交换后仍为 `[4, 6]`）；`vl001_dual_source`（`[10, 10]` ↔ `[8, 12]` 生成同一 `9-methylnonadecane`）；`vl017_dual_source`（`[10, 10, 10]` ↔ `[8, 12, 10]`）。
- **几何直觉：** 从梳状主链尾部逆向剥离可唯一确定所有后续单体长度；唯独最初两个单体交汇的支链点，将 2 个碳在首对间转移不会改变未标号树同构类。在 `{8, 10, 12}` 上枚举全部 3<sup>2</sup> + 3<sup>3</sup> + 3<sup>4</sup> + 3<sup>5</sup> = 360 条序列，恰得 **320** 棵不同树（280 单源 + 40 双源，0 误差）。

### 3.2 `T2`：等长 `W` 割边分解与单向必要判据 (`V3TheoremT2.lean`, 60 定理)

静态 4D 度数向量 *c* = (*n*<sub>1</sub>, *n*<sub>2</sub>, *n*<sub>3</sub>, *n*<sub>4</sub>) 与 9D 边度向量 *v* = (*m*<sub>12</sub>, …, *m*<sub>44</sub>)（前作 *P*<sup>0</sup> / *Q<sub>n</sub>* 多面体特征）**无法**区分可达与不可达树。例如在 `F = [10, 10]` 下：

- `Y(1, 8, 10)` 与 `Y(1, 7, 11)` 拥有**完全相同**的 `c = (3, 16, 1, 0)` 与 `v = (2, 1, 0, 14, 2, 0, 0, 0, 0)`；
- 然而 `y_1_8_10_reachable_W_10_10` 证明前者在 `W` 下可达，而 `y_1_7_11_not_reachable_W_10_10` 通过 `T2` 排除后者；
- `Y(2, 7, 10)` 则见证了 **W \ M** 的严格分离。

`T2` 严格区分了**充要刻画**与**快速单向检查器**：
- **充要定理 (`theorem_T2_equal_length_iff`)：** 对 *F* = *L<sup>r</sup>* (*r* ≥ 1, *L* ≥ 4)，树 *G* 在 `W` 下可达**当且仅当**存在合法的归纳割边分解 `EqualLenWDecomp r L G`，要求每个接入单体从 C<sub>0</sub> 或 C<sub>1</sub> 端挂接，且 *r* − 1 条桥边恰好是两侧连通分量顶点数能被 *L* 整除的边（`theorem_T2_equal_length_cut_edges_unique`）。
- **单向必要检查器 (`checkT2EqualLenW_false_imp_unreachable`)：** 检查 *n* = *rL*、Δ(*G*) ≤ 3、恰好 *r* − 1 条 *L*-整除割边以及残差子图为 *L*-顶点路径。若返回 `false`，必不可达。
- **逆命题反例 (`checkT2EqualLenW_converse_false_5_5`)：** 10 碳树 `midJoin55`（两条 5 顶点链在**中点**相连）通过 `checkT2EqualLenW (2, 5)`，但在 `W` 下从 `[5, 5]` **不可达**。这是 V3 早期版本审校中修复的重要逻辑收紧点。

### 3.3 `T3` & `T3d–f`：证书健全性、反向剥离与走步消除 (`V3CertsT3.lean` + `V3ReversePeel.lean`, 50 + 26 定理)

- **双入口健全性：** `verifyPosCert_sound` 与 `checkRawGraphProposalStrictV3_sound` 保证接受阳性证书即存在合法闭态轨迹与显式顶点双射（`regression_Y1810_vs_Y1711_strict_rejected` 拦截错配双射；计数级初筛 `checkRawGraphProposalV3` 仅作候选预过滤，已修复 `Q [4]` 单体边界）。
- **阴性证书健全性：** `verifyShortNegCert_sound`（守恒、价态、`T4`、`T2`、无季碳与 1-WL 置换排除）与 `verifyClosedSetNegCert_sound` 保证一旦验签通过即严格不可达。
- **闭检查二分性 (`theorem_T3_closure_dichotomy`)：** 只要 `exactReachableClosure` 通过 `isClosedInv` 闭性校验，闭包内所有状态均被证明从 `initV3` 真可达（注意：未声称一般情形下燃料 `fuel` 必存在）。
- **反向剥离与闭集健全性 (`V3ReversePeel.lean`)：**
  - `T3d` (`theorem_T3_reverse_peel_complete`)：任意 |*F*| ≥ 2 的可达树必存在严格更小的可达结构父节点 (*P*, *F*<sub>prev</sub>)，经 `RevPeelStep` 相连。**重要限制：** `RevPeelStep` 抽象掉了金属位点位置与行走历史，故 `T3d` 是**必要结构父条件**，而非反向充分性定理。
  - `T3e` (`theorem_T3_reverse_closed_set_sound`)：在假设 `hclosed` 下，覆盖 (*G*, *F*) 同构与置换类且叶节点全部被反驳的有限集合构成有效排除证书。
  - `T3f` (`theorem_T3_post_exhaustion_walk_eliminable`, **V3.7 新增**)：一旦 `F_rem = []`，后续任何转移均无法再触发增长步，因此所有后置 `chainWalk` 都不改变碳树结构，可直接立即执行 `hydrogenate`。这为前向核验器省略耗尽后链行走提供了正式证明。

### 3.4 `T4`：受限模板 `Q` 的精确步数反演 (`V3TheoremT4.lean`, 25 定理)

对于任意实现树 *G*（*r* = |*F*|, *q* = *n*<sub>4</sub>(*G*), *m* = *m*<sub>44</sub>(*G*)）的合法 `Q` 轨迹，若普通插入、二聚体偶联、三聚体偶联步数分别为 (*i*, *d*, *t*)，则 `theorem_T4_step_counts` 严格证明：

```text
t = m,    d + 2t = q,    1 + i + 2d + 3t = r
```

且所有季碳诱导子图的最大度 ≤ 1（不能出现 3 个季碳串接成星型或 2-路径中心）。直接推论 `theorem_T4_Q_n4_zero_imp_W`：*q* = 0 ⇒ *d* = *t* = 0 ⇒ *G* 必已在 `W` 下可达。这严格强于 V2 时代的弱界 *q* ≤ max(0, *r* − 2)（例如 *r*=4, *q*=2, *m*=0 立即导出 *i* = −1 < 0），并在 95 条 V2 季碳记录上 95/95 吻合。

---

## 4. 纯 `Std` Lean 4.36.0 架构与可信计算基（TCB）

- **零 Mathlib 依赖：** 7 个 V3 模块（**289** 条定理）仅基于 4 个只读 V2 基础模块（`Core`、`Polytope`、`Catalysis`、`SubPolytopes`，95 条打包定理；完整封存的 V2 档案另含 449 条定理）及 Lean 4.36.0 标准库 `Std` 编译，总构建耗时约 `102 s`。
- **公理与卫生审计：** `src/v3_lean.sh` 强制检查单文件单命名空间、零编译警告、零禁用关键字（`sorry`、`admit`、`native_decide`、`unsafe`、`implemented_by`、自定义 `axiom`），且 `V3Audit.lean` 逐条校验 `#print axioms` 仅落入 `{propext, Classical.choice, Quot.sound}`。
- **480 例内核重放 (`V3Replay480.lean`)：** 80 个有效块去重后为 **62 条唯一严格阳性轨迹**（覆盖 **50 棵唯一未标号目标树**），400 个 `H1–H8` 负例去重后为 **322 条唯一计数级初筛拒绝**，全部通过 `:= rfl` 内核归约（`H3` 提高 `maxRecDepth`/`maxHeartbeats` 仅用于归约，零 `native_decide`）。
- **必须诚实披露的实现层边界：**
  1. **证书验签语言层：** 归档的 33 份 `reverse_closed_set_neg` JSON 证书（12 `D2` + 19 `D2_holdout` + 2 `D3`）目前由独立 Python 验签器 `src/v3_verify.py` 逐份重放，而非逐份转译进 Lean 内核。
  2. **去耦合与防篡改加固：** `src/v3_verify.py` 对 `src/v3_search.py` **零导入**，强制执行首读重复 JSON 键拒绝（`object_pairs_hook`）、逐状态字段白名单、逐分支精确 `reason` 核验以及 `T1` `decode_pure12_sequences` 重算；另有完全独立的 `src/v3_audit_reverse_33.py`（零辅助函数复用）复核了全部 33 份闭集：180 个展开状态（含 `H039`）+ 21 个 `T4` (*i* = −1) 剪枝叶节点 = **201 个非单体闭态** + **26 个分支单体叶**（无剪枝对照：207 + 35，0 个可达线性单体）。
  3. **JSON-to-Lean 桥接与保位点树同构合并**仍属未来工程化边界。

---

## 5. 实验基准、重编号敏感性与文献评估 (`D1–D3`)

| 数据集 | 规模与构造 | 核心指标 | 关键审计与局限 |
| :--- | :--- | :--- | :--- |
| **`D1`** | 16 多重集 / 48 集合 (*r* ∈ {2, 3}) | `sym_diff = 0` (48/48) | 所有 10/10 *r*=3 均满足 **W<sub>adj</sub>** ⊊ **W**（如 `[8,10,12]`：1,086 vs 517） |
| **`D2_holdout`** | 60 棵 C<sub>32</sub>–C<sub>64</sub> 树，无 `T4` 靶向 | 展开数 **`-23.91%`** (`230→175`)，0/60 分歧 | 距内部 25% 目标差 **1.09 pp**；**20-seed 顶点重编号均值 `24.68% ± 1.38%`** (`[21.21%, 26.81%]`，2,400 次求解 0 分歧)；`M` 贡献 65.5% 节省，`W` 仅 2.04% |
| **`D2`** | 120 棵 C<sub>38</sub>–C<sub>70</sub> 树，60 硬负例 | 展开数 **`-49.06%`** (`693→353`)，0/520 跨配置分歧 | **20-seed 均值 `49.43% ± 1.38%`** (`[47.34%, 51.90%]`，4,800 次求解 0 分歧)；禁用 `T1` (`B2_no_T1`, 2.139 s) 反而比全量 `B2` (2.291 s) 略快；剔除 12 个 `T4` 靶向负例后，108 题时间降幅仅 **5.75%**（CI `[-8.35%, 17.60%]`），但展开降幅仍为 **26.03%** |
| **`D3`** | 12 个 A 级文献骨架（14 对，56 份证书） | 56/56 验签；0/42 非 `W_adj` `B2`-vs-`B1` 分歧 | 区分 `A-exp` (9) 与综述转引 `A-ref` (3：`A01/A04/A06`)；`D3-A12` (`D22h`, `US8373011B2`) 是唯一 `Q \ W` 文献例 |

### `D3` 四向敏感性分析（对应 SI 表 S8b）

| 指标 | 主分析 (12) | 剔除 `D22h` (11) | 剔除 `A-ref` (9) | 同时剔除 (8) |
| :--- | ---: | ---: | ---: | ---: |
| 骨架--进料对 | 14 | 13 | 10 | 9 |
| 验签证书 | 56/56 | 52/52 | 40/40 | 36/36 |
| `YES / NO` 总计 | 40 / 16 | 39 / 13 | 28 / 12 | 27 / 9 |
| `Q` 可达且 `W` 不可达对 | 1 | 0 | 1 | 0 |

关于 **`D3-A12` (`D22h`, 11-methyl-11,13-dioctyltricosane, C<sub>40</sub>H<sub>82</sub>)**：`US8373011B2` 报道其占 C<sub>40</sub> 产物的 76 mass%、占蒸馏残渣的 70 mass%（分离纯度未报告），经 SMILES / IUPAC 名称构树 / 模型对照三方 AHU 一致核验。Lean (`d22h_distinct_Q_witnesses`) 与 `d3_certificates.jsonl` 给出两条**步数计数均为 (*i*, *d*, *t*) = (1, 1, 0) 但顺序不同**的合法 `Q` 轨迹——这证明模型允许不同路径通向该骨架，但**不能**据此判定真实实验机理究竟走了哪一条。

> **关于计时指标：** `D2`（开启 `tracemalloc`）与 `D2_holdout`（关闭 `tracemalloc`）的时间列均冻结自 V3.2 嵌入式验签快照，**主评价指标为顶点序敏感性已审计的状态展开数**，不应跨数据集直接对比绝对耗时。

---

## 6. 次级探索性 QSPR 负结果与数据溯源审计 (`WP1/WP3`)

论文有意将 QSPR 性质预测降级为 SI 第 S6 节的诚实对照实验，揭示了小样本烷烃数据集在碳数外推上的系统性陷阱（由 `src/v3_audit_qspr_provenance.py` 全数据驱动审计）：

- **密度标签溯源：** 在 40 °C 与 100 °C 两个温度下，**72/76** 条运动粘度 (ν) 记录、**38/38** 条粘度指数 (VI) 记录与 **8/8** 条 C<sub>30+</sub> 记录的密度来源于拟合公式 `Ewen2026_VDNSExpansion`（仅 4/76 为 ThermoML 实验密度）；76/76 严格满足 ν = η / ρ（误差 < 10<sup>−4</sup>）。
- **划分边界：** C<sub>29</sub> 正二十九烷 (`TM-020`) 被排除出 ≤ C<sub>28</sub> → C<sub>30+</sub> 外推测试集，但在全量 5 折 `GroupKFold(n_C)` 中保留；C<sub>30+</sub> 测试集中季碳烷烃数为 **0**；`Set_C` 全部 80/43 个分子均使用 `GFN2-xTB` 构象能量（0 失败）。
- **嵌套外推失效与 `WP3` 强基线：** 严格 ≤ C<sub>28</sub> 内层 CV 选出的 `Set_A/Ridge` 在 C<sub>30+</sub> 上 MAPIE 90% 交叉保形覆盖率坍缩至 **0.25–0.50**（*T<sub>m</sub>* RMSE = 33.96 °C）。在**折内**特征过滤（`FiniteNonConstantFilter` 嵌入 `sklearn Pipeline`）下，`VeriChem_Nested` 在 5 折 `GroupKFold(n_C)` 上优于 `MorganFP_2048` 与 `WL_GraphKernel_KRR`（全部 6 个主目标 95% CI > 0），但与 `MorganFP_plus_3D`/`RDKit2D_plus_3D` 的 12 项对比中有 11 项 CI 跨零。
- **`Ipc` 事后归因：** `RDKit2D_plus_3D/Ridge` 在 C<sub>30+</sub> 上出现极端爆炸预测，事后置零 `Ipc` 项（非重训模型）隔离出两个罪魁祸首：动力粘度 η 由 **`VP-080` (C<sub>48</sub>，缺密度，|*z*| = 41,020.24)** 主导（`log10_eta40` RMSE `194.588 → 0.166`），运动粘度 ν 由 **`VP-079` (C<sub>38</sub>，|*z*| = 504.33)** 主导（`log10_nu40` RMSE `2.651 → 0.173`）。

---

## 7. 快速复现与开放研究方向

### 7.1 三级非破坏式校验命令

```bash
bash verify_v3.sh --quick   # SHA-256 + pytest（含 236 份证书实时重放与 5 份审计 JSON 校验）
bash verify_v3.sh --check   # 增加纯 Std Lean 4.36.0 全量编译与 289 定理公理指纹比对
bash verify_v3.sh --paper   # 增加主文与 SI 的 Tectonic 零警告重编译及 pdftotext 逐字节比对
```

### 7.2 值得跟进的开放问题

1. **Lean 内核级 `reverse_closed_set_neg` 重放器：** 将 33 份 Python 审计通过的反向闭集证书经由保位点树同构规范化与 JSON-to-Lean 桥接直接接入 `V3ReversePeel.lean`，彻底消除 Python 验签层 TCB。
2. **一般 `W` 下的高效多项式/可判定性判据：** `T2` 目前仅刻画等长 *L<sup>r</sup>* 情形，对于异长多重集且含自由链行走的情形仍依赖剪枝搜索。
3. **非理想与立体化学扩展：** 将顺反/非对映异构、多金属活性位点（multisite MAO）、环化与氢转移副反应纳入更精细的标签化超图重写规则。
4. **预注册盲测与季碳 C<sub>30+</sub> 物性数据：** 当前 `D2_holdout` 仍受限于采样依赖且 C<sub>30+</sub> 无季碳样本；引入独立预注册文献盲测与高碳数季碳实验粘度将极大增强方法学与 QSPR 评估效力。
