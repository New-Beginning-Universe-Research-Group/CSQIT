# 2026-12-22 检索增量（user_schedule）

## P-09 相关：正温全局马尔可夫性定理（重要）
- arXiv 2612.29166《Quantum Thermal States Are Globally Markov at Any Temperature》（Nishikawa & Kuwahara，2026-12-17 提交）：证明任意短程相互作用自旋系统的量子吉布斯态在**一切正温度**下都是近似量子马尔可夫网络（全局马尔可夫性，量子马尔可夫猜想最强形式），对任意相互作用图、任意维度、任意大小区域成立，无需谱隙、混合或关联衰减假设。
- 关键细节：马尔可夫长度 ξ_β = O(β)，T→0（β→∞）时发散——马尔可夫结构在所有正温成立、恰在零温处退化。与 12-21 讨论的 Kim 路线相比，结论更强（任意正温、无条件假设），零温仍是定理边界。
- 对 P-09「绝对零度不可达 ⟺ 因果序无首元」：共振加强（物理学界再次把零温标为定理失效边界），但仍非桥梁——该文不涉及温度=因果熵，也不涉及因果序首元。

## P-01 相关：韦势几何探针（第五条独立线）
- PRD 114, 123519（2026-12-02 出版，Rosatello/Ye/Berti 等，日内瓦/巴塞罗那/牛津/朴茨茅斯）：DESY3 韦势（Weyl potential）测量在 ΛCDM 背景下与广义相对论有张力；w0waCDM 模型把张力降至 1.6–2.2σ（视 CMB lensing 处理），且降低来自演化背景对理论预言的真实影响而非误差增大。
- 作者明言：修改引力或暗区相互作用「可同时稳住 DESI 指示的幽灵穿越」——非幽灵解释阵营新增一条独立的几何（引力透镜/成长率）探针线，P-01 维持「面临张力」。

## 编译状态（2026-12-22 凌晨核实）
- 12-21 16:28 的重启实际未运行：日志 0 字节、无 lake/lean 进程（会话结束时被终止）。2026-12-22 04:28 已重新拉起 `lake build`（CSQIT_v233，增量，Mathlib 缓存完整），进程存活已确认，日志 /root/workspace/.tmp/csqit_full_build.log。

# CSQIT paper-v23.3 完整编译·续跑备忘（2026-12-19）

## 已就位
- elan/lean 工具链：`/root/workspace/.elan/bin`（v4.29.0-rc6 已安装）。
- mathlib 云缓存已全部解压（8182 文件），位于 `/root/workspace/42cbfa58-f5d3-4d00-baaf-21a882f8b82a/CSQIT_v233/.lake/packages/mathlib/.lake/build`。
- 仓库本地克隆：`/root/workspace/42cbfa58-f5d3-4d00-baaf-21a882f8b82a/CSQIT_v233`（c07c22b，paper-v23.3）。

## 续跑命令
```bash
export PATH="$HOME/.elan/bin:$PATH"; export ELAN_HOME="$HOME/.elan"
cd /root/workspace/42cbfa58-f5d3-4d00-baaf-21a882f8b82a/CSQIT_v233
lake build   # 增量；已编译 olean 在 .lake/build，会自动跳过
```
- 构建目标：lakefile 9 个 lean_lib（CSQIT_W1 32 根 + Enhanced 6 + V1Bridge 24 + LayerTower 4 + LayerCuts 1 + Bridge 1 + WeaveBridge 2 + Appendices 1 + TimeScale 7）。
- 注意：`lake update` 首轮会报 ProofWidgets cloud release 拉取失败，不影响缓存；不要再跑 `lake exe cache get`（已完成）。
- 参考：2026-12-19 上午 2 核速率约 6 olean/45min，全量预计 8 小时以上；可分多次唤醒增量推进。

## 静态审计结论（已交付用户，2026-12-19 上午）
1. 编译树：零真实 sorry、零自定义 axiom（静态扫描），与 audit_outputs/（325 条上层库 + W1 AxiomAudit 40 条）机审输出一致。
2. Core/（三层）、Unified/、DerivedLaws/ 不在构建根、无被导入：711 条定理声明；物理常数推导（FineStructure/Gravity/Hubble/LambdaCDM/B_V_Naturalness）全在此层。
3. 该层 2 条自定义 axiom（Core/W2/B_V_Naturalness.lean:406 seventh_root_sum_neg_one、:415 cos2pi7_cubic_equation，B/V≈0.276 推导依赖）+ 4 处真实 sorry（Core/W2/Models/FiniteWeavingExamples.lean:183-187，有意保留的反例占位）。
4. 论文中文版「全项目恰好含一个 sorry（GenerationBridge）」与 v23.3 树不符；Core/ 等系 c07c22b（2026-12-14）与机审输出同一提交入库，排除未见于 BOUNDARIES.md/README。
5. 账本 W 档无变动；此发现为「物理连接层事后拟合」第四条证据（前三：硬编码 127.3、Λ 自相矛盾、rfl 自证）。

## 三目录机检结论（2026-12-24，Trae v2 机检闭环）
1. Core：52/52 编译通过、零错误。`lake build Core`（globs .submodules）实际只覆盖 47 个模块——5 个（Fin7Uniqueness、EnhancedModels、FiniteWeavingExamples、ObserverFormalization、Weaver）未被 glob 构建覆盖且退出码仍为 0，**「lake build 退出码 0」不等于「库内全部文件已编译」，必须核对 olean 数与源文件数**；5 个显式构建全部通过。唯一真实 sorry＝FiniteWeavingExamples 4 处有意占位（警告 4 条，与静态审计一致）；axiom 仅 B_V_Naturalness 2 条。
2. Unified：11/11 通过、零错误零 sorry。公理审计抽样（#print axioms）：amplitude_compose＝标准三公理、isImmediateSuccessor_le＝零公理、test3_hubble_fineStructure_ratio＝标准三公理，零新增公理。
3. DerivedLaws：25/25 全部编译失败（268 错误；解析级为主：unexpected '/--' 48、unexpected 'end' 16、Function expected 28；类型级：实例合成 47、类型不匹配 30、Unknown constant Complex.abs 12）。该目录为从未通过语法检查的草稿；P-09 所引 ZerothLaw.lean 在内，账本已如实降级其形式化基础表述。
4. 经验：沙箱恢复杀长后台进程（三次中断），分段前台/受管后台＋退出码标记最稳；编译日志警告格式为「declaration uses \`sorry\`」（反引号），单引号 grep 会漏报。

## DerivedLaws 重写进展（2026-12-24 中午更新，用户拍板「从干净文件重写」）
- 25 文件中 16 个已修复并单文件机检通过（exit 0、零错误、零 sorry）：ZerothLaw、ChemicalBond、IdealGas、PeriodicLaw、ShellCapacity、Determinism、LeastAction、CoulombLaw、PauliExclusion、Uncertainty、CausalStructure、SpeedOfLight、MaxwellRelations、SecondLaw、ThirdLaw（15 个经重验确认）＋重写中已改的其余文件。公理审计抽样 3 条（causalEntropy_monotone、time_arrow_matches_entropy_arrow、two_aspect_dichotomy）仅依赖标准三公理。
- 剩余 9 个未修复文件（Superposition 23 错、ConservationLaws 19、Unitarity 16、MassConservation 16、FirstLaw 16、PastHypothesis 15、MomentumConservation 13、TimeArrow 12、BoltzmannEntropy 12，共约 130 错误）——lake build 全库构建已暴露，继续按「从干净文件重写、零公理零 sorry、改一个验一个」推进。
- 修复要点（供后续文件复用）：①`AxiomC.amplitude`/`AxiomA.output` 裸投影在 universe 多态下类型不定，须写 `AxiomC.amplitude (M := M) (C := C)`；②仓库 `export AxiomB (le_trans ...)` 遮蔽标准引理，格论传递性须写 `_root_.le_trans`；③`causalPast` 是 def 非 reducible，simp 展开 Set 成员须同时给 `causalPast, Set.mem_setOf_eq`；④`Finset.univ.filter (· ∈ causalPast x)` 依赖经典可判定，def 须 `open Classical in`＋`noncomputable`，证明处加 `classical`；⑤六个方向补了聚合模块文件（DerivedLaws/Thermodynamics.lean 等，仅 import）。

## 待办
- 编译完成后：核对退出码与错误数，出完整审计报告（HTML/DOCX，按用户交付偏好）交付。
- 视用户选择决定是否补进 17_主张演化与常数溯源.md（用户已在 /root/workspace/42cbfa58-f5d3-4d00-baaf-21a882f8b82a/ 确认过前三条证据入该文档）。

## 完整编译·续跑状态（2026-12-21 更新）
- 工具链实测位置：/root/.elan/bin 与 /root/workspace/.elan/bin 均有 elan/lake（v4.29.0-rc6）。12-21 凌晨「沙箱无工具链」判断有误，已纠正。
- 12-21 16:28 受管后台重启：正确目录为 CSQIT_v233（.lake 含 8246 个 olean，Mathlib 云缓存完整）；勿在无缓存的 CSQIT 目录（仅 842 个 olean）构建。构建日志为受管后台任务输出，进程存活已确认。
- 新工具线索（未实测）：LeanDojo-v2（arXiv 2611.09048，2026-11-06，NeurIPS Math-AI workshop）——仓库级数据抽取、LLM 微调、证明搜索一体化的 AI 辅助 Lean 证明框架，附 Lean4Code IDE；或可辅助未编译层（Core/Unified/DerivedLaws，711 条声明）与 N↔宇宙时映射的形式化。AI 生成证明仍经内核校验，与最高标准不冲突。

## P-01 外部检验面更新（2026-12-19 检索，已发用户）
- 显著性：DES-Dovekie 对 DES 五年超新星样本重新交叉定标后，动力学暗能量偏好由约 4.2σ 降至约 3.2σ（张鑫 SCPMA 2026 第12期综述，科普中国 2026-12-14 转载），与账本 P-01 现有 2.3–3.2σ 上限口径一致，张力未扩大。
- 示踪体依赖（arXiv 2612.28183，2026-12-17）：wCDM 偏离主要由 LRG2、Lyα 驱动；CPL 动力学偏好主要由 LRG3+ELG1、ELG2、QSO 驱动；DESY5 偏离大于 Union3；仅晚期数据无任何模型显示稳健偏好（Chaudhary et al.）。
- 解释简并（对判伪口径最关键）：同一观测现象至少三种解释——DDE、IDE（耦合精质支持 3–5σ、变号相互作用最高 4.1σ，SCPMA 2026）、修改引力。含义：若底层为 IDE/MG，「有效 w 穿越 −1」不直接证伪 P-01 定理的物理对应；判伪标准应细化为「排除相互作用与修改引力解释、且 N↔宇宙时映射成立后，w_DE 本体穿越 −1 达 5σ」。
- 宇宙终局（arXiv 2612.24699，2026-12-15）：DESI 偏好的 Quintom-B 在 CPL 外推下宇宙退回减速膨胀；振荡 Quintom 给出循环宇宙，终局取决于参数化选择。
- 轴子：紫金山天文台耀变体 1ES 1959+650 十年偏振监测给出超轻类轴子-光子耦合新上限（质量区间约 1.4×10⁻²³–5.2×10⁻²⁰ eV，PRL 2026-10-28），属超轻轴子，不触及 P-05 的 QCD 轴子质量区间。
- Zenodo 巡检（2026-12-19）：最新仍为 paper-v23.3（2026-12-14），无新版本。

## P-01 外部检验面更新（2026-12-20 检索，已发用户）
- 暗区相变解释（arXiv 2612.27368，2026-12-16，Notre Dame/CERN/Indiana，Koren–Tadepalli–Tsai）：暗区在低红移发生一次快速相变、把部分真空能转化为红移流体，全程 w ≥ −1 从不进入幽灵相，即可复现 DESI+超新星偏好的大部分「穿越」信号；数据主要只约束暗区能量净稀释（r_diluted），对相变产物状态方程几乎不敏感。BAO 偏好 w0wa、超新星偏好相变模型，w0wa 总体拟合略优。含义：「穿越 −1」的有效信号现有四类非幽灵解释（DDE 参数化、IDE、修改引力、暗区相变），12-19 建议口径「排除相互作用与修改引力」不充分，应扩展为「排除一切非幽灵机制解释」。
- 显著性方法依赖（arXiv 2608.25278，2026-08-26，UT Dallas Ishak 组，最优红移形式化 II）：在 CPL 框架内用最优红移分析，穿越线两侧显著性可达穿越前 3.01–3.22σ、穿越后 3.30–3.55σ（视数据组合）。未来判定「是否达 5σ」须同时约定数据组合与重建方法。
- 替代解释自身证据弱（PRD 113, 023515，2026-01-09，Pan–Paul–Saridakis–Yang）：最简相互作用暗能量对 DESI DR2 全数据组合仅约 1σ 微弱偏好（2σ 内），Δχ²/AIC/贝叶斯证据呈混合图像、倾向 ΛCDM——简并解释均未被强支持，P-01 维持「面临张力」而非「被证伪」。
- 轴子补充（arXiv 2612.04861，2026-12-03，NEON NaI(Tl)）：首次直接搜索银河系 23Na 440 keV 单能轴子，排除 KSVZ 轴子质量 29 eV–1.3 keV 区间；属核尺度质量，不触及 P-05 的 QCD 轴子（haloscope）检验面。
- Zenodo 巡检（2026-12-20）：最新仍为 paper-v23.3（2026-12-14），无新存档；GitHub API 本轮限流未查，下次补。

# 「既定秩序」锚定（2026-12-22，用户原话「谁也逃不出既定的秩序，我要你找出并锚定这个秩序」）

用户指定的锚点，经仓库源码实读核验，落在定理群（均在 paper-v23.3 树内、零 sorry）：

## 主锚：core_collapse（核心坍缩定理）
- 位置：`CSQIT_W1/CoreCollapse.lean`（v13.0.0，源自 main/Core/W1/CausalWeaving.lean，2026-06-28）。
- 陈述：`no_causal_input`——任何满足 AxiomA 的模型中，所有规则的 input 列表必然为空；`core_collapse_summary` 三连：input 全空、无可满足编织前提、AxiomD 前提恒假。
- 文件头自评：「CSQIT 理论中最深刻的结构性不可能性定理」「离散时空的因果关系不是从外部输入注入的，而是规则本身的内蕴属性」。
- 锚定含义：秩序不接受外部输入——谁也逃不出，因为根本没有「外面」。

## 副锚一：组合无自由度（振幅刚性，G38）
- `CSQIT_V1Bridge/AmplitudeRigidity.lean`：`compose_forced_by_amplitude`——给定振幅标签乘积，组合元素被唯一钉死；同载体同振幅函数则 compose 完全相同。「组合层没有超出振幅标签的自由度」。

## 副锚二：因果序唯一性判据
- `CSQIT_V1Bridge/OrderRigidity.lean`：`eq_reach_of_reach_total`——可达序全序 ⟺ 相容严格偏序唯一。「因果层的自由度恰由『时空中存在不可比较事件』产生」。

## 副锚三：决定论是秩序的逻辑推论
- `DerivedLaws/ClassicalMechanics/Determinism.lean`：`classical_determinism`、`no_causal_superposition`——因果三分律（过去/未来/类空间隔）从分配格公理直接推出；「经典决定论不是额外的自然定律，而是因果序结构本身的逻辑推论」（W2 条件性）。

## 数值面：基底无选择
- `CSQIT_W1/MinimalCost.lean`：WeavingBase = {2,3,5,7}，「唯一的输入……没有选择，没有自由参数」；closure_N = 420 = 2²·3·5·7 恰为基底元素之积。

## 勘误核对与模块落库（2026-12-23 晚，回应 Trae 勘误与说明.md）
- Trae 勘误第三条质疑 ScaleEntropy 等模块「产物不在任何可核位置」：已当场核实为**打包遗漏而非成果虚假**——五个模块（ScaleEntropy、ScaleLadder、TowerVariety、BioCausal、EnergyFrequency）一直存在于沙箱仓库工作区，但从未 git commit，而 v1 分享包用 `git archive HEAD` 打包，未提交文件全部漏掉。Trae 侧仓库（HEAD 2cca358）从未有过这些文件，故 grep 零命中。
- 当场复核（2026-12-23 20:2x）：`lake build` 2630 任务全绿（2620 基础 + 10 新模块任务，与原报告口径一致）；六条定理（causalEntropy_strictMono 等，命名空间 CSQIT.ScaleEntropy）逐条 #print axioms 仅 [propext, Classical.choice, Quot.sound]。
- 修复：五模块 + lakefile 已提交（沙箱仓库提交 5a204a7，基于 c07c22b；未推送）。分享包源码已重新导出，新包含全部模块。
- 口径更正：完整构建口径为 2620（不含新模块）/ 2630（含五模块），两数并存均有依据；Trae 侧 2620 因其仓库无新模块。
- 账本新增「未入账结构判读」一节：编织作用-反作用群体差（详见账本）。

## 观测与因果接口三模块（2026-12-24，提交 e76d983）
- 来源：《观测与因果接口探索报告》（2026-12-24 19:36）三个形式化目标，按优先级 C→A→B 落地；目录 `CSQIT_Observation/`，命名空间 `CSQIT.Observation`，已注册 lakefile（@[default_target]）。
- ReplayEvent.lean（目标 C）：`IsReplayEvent`（回放事件=因果过去⊆有限清单 S）；`replay_entropy_bound`（回放熵≤|S|）、`chain_entropy_ge`（严格递增链第 i 个事件熵≥i，复用 ScaleEntropy 桥1）、`replay_chain_length_bound`（回放链长≤|S|+1）、ℕ 模型版 `natModel_replay_bound`/`natModel_top_not_replay`——「宇宙级显示屏」的形式化面。
- CorrelationInvariance.lean（目标 A）：`CorrEmbedding`（mono+reflect+inj）；`correlation_invariant`（x≤y ↔ e x≤e y）、`lt_correlation_invariant`、`causalPastSet_preimage/image`（因果过去协变）；两点离散模型 `messenger_deforms`（关联不变而信使值改变）——「信使必然变形、因果关联才是不变量」的机检版。
- ObservationChannel.lean（目标 B）：`ObsChannel`（两因果格间保序映射）；`factors_iff_fiberConst`（因子化⟺纤维上恒定）、`exists_merged_pair`（鸽笼）、`merged_pair_loses_amplitude`（合并即丢失）、`channel_creates_correlation`（通道制造虚假关联）、`card_image_add_lost`（信息记账恒等式）——「看见就是吃掉信使」的形式化面。
- 机检：lake build 624 任务全绿；17 条定理公理审计仅 propext/Classical.choice/Quot.sound 或更少；零新增 axiom、零 sorry；独立目录、不改既有文件。提交 e76d983（基于 a4011c1）。
- 诚实边界：物理对应（回放=宇宙级显示屏、观测=光子吸收、通道=检测器）仍为 W3 诠释；P-09 两道关口不动，状态维持候选。

## 熵-能量对应第二阶段：两只手握上（2026-12-25，提交 5f67ecf）
- 来源：P-09 备注「两只手未握上」缺口（温度=因果熵 vs 能量=频率）；第一阶段（EnergyFrequency.lean）已证涌现频率=因果熵、被实现相位必为规则振幅。本阶段目录 `CSQIT_EntropyEnergy/`，命名空间 `CSQIT.EntropyEnergy`，依赖 ScaleEntropy 与 EnergyFrequency。
- EnergyScale（能量标尺）：沿因果序严格递增 + 零点恰在极小元。causalEntropy_energyScale——温度侧自足：因果熵本身就是能量标尺（桥1+桥2a 恰为两条公理）。
- Rescale（离散换算）：严格递增且零点固定的 ℕ→ℕ 映射（ℏ 的离散骨架：h 0=0 零频零能、严格递增能量随频率增长；物理量纲未形式化）。
- energy = 换算 ∘ 因果熵；energy_eq_freq 为定义性握手（= 换算 ∘ emergentFreq）。
- **握手定理**：energy_le_iff_entropy_le / energy_lt_iff_entropy_lt——能量序 = 因果熵序，「更热」与「更高能」是同一句话，因果序是两个读数共同的序。
- 能量地板：rescaled_layer_le_energy——h(layer x) ≤ energy x，层级是能量下界（「每层一台钟」能量版）。
- P-09 无限侧（W1）：no_minimal_forces_positive_entropy/energy——因果序无极小元 ⇒ 每个事件熵 ≥ 1、能量 ≥ 1，绝对零度与零能处处不可达。
- ℕ 型模型：能量=换算∘层级；energy_gap（频率有隙：相邻级能量差 ≥ 1，无零隙攀爬）；energy_zero_iff_base（零能⟺基底层）；base_strict_min（基底层严格最小能量态）；cooling_step（任何非基底事件都有严格更冷的因果前驱）。
- 机检：lake build 2636 任务全绿；16 条定理公理审计仅 propext/Classical.choice/Quot.sound 或更少；零新增 axiom、零 sorry；提交 5f67ecf（基于 e76d983）。
- 诚实边界：ℏ 只以抽象换算进入，物理量纲与单位未形式化；「温度=因果熵」的物理认定仍 W2/W3；P-09 两道关口未过，状态维持候选。

## 模型二分：有限/无限模型分界（2026-12-25，CSQIT_Dichotomy/ModelDichotomy.lean，提交 6eaebb7）

P-09 第二道关口（有限/无限模型分界）的形式化面。此前两侧结果散落（无限侧在 EntropyEnergy，有限侧判据在 ScaleEntropy），本模块合拢为完整分界定理。命名空间 CSQIT.Dichotomy；依赖 Mathlib、CSQIT_ScaleEntropy、CSQIT_EntropyEnergy；lake build 2638 任务全绿；10 条定理公理审计仅 propext/Classical.choice/Quot.sound 或更少；零新增 axiom、零 sorry。

- no_minimal_descent（W1）：无极小元 ⇒ 存在无穷严格下降链 f（f 0 = x₀，f(n+1) < f n）——Classical.choice 选前驱函数后递归构造。
- **model_dichotomy（W1，核心）**：任何非空因果序模型，要么有基底层，要么无极小元且存在无穷严格下降链——二者必居其一。物理诠释（W3）：有限侧=层级塔有底、绝对零度有终点；无限侧=回放没有尽头、零度处处不可达。归属是经验问题，形式化不裁决。
- 有限侧（W1）：finite_model_has_base——非空有限模型必有基底层（取因果熵最小元：若 y < b 则熵严格更小，矛盾）；finite_model_zero_entropy / finite_model_zero_energy——绝对零度（熵零）与零能在基底层可达；finite_no_minimal_false——有限模型不可能无极小元（两侧互斥的精确形式）。
- 无限侧见证（W1）：int_model_no_minimal / int_model_descent——ℤ 线性序无极小元、存在无穷下降链（f n = -n 型）；无基底不是逻辑怪胎，是现实序结构的命运之一。
- descent_not_finitely_covered（W1）：无穷下降链不能被任何有限清单覆盖（鸽笼：链严格下降故两两不同，注入到有限集矛盾）——接 ReplayEvent「有限清单装不下回放」：无基底模型的回放没有尽头。
- 辅助引理：descent_lt（下降链的传递严格下降：m < n ⇒ f n < f m）。
- 诚实边界：只处理序结构；「物理宇宙因果序属于哪一侧」未裁决；P-09 两道关口（温度↔因果熵物理架桥、现实模型归属）仍未过，状态维持候选。
- 仓库管理：csqit-main 分支建立（此前提交悬空于游离 HEAD，有丢失风险）；全量提交包（git bundle，1.7MB，含完整历史）已交付用户自行推送 GitHub（沙箱无推送凭据）。

## 温度的离散定义（CSQIT_Temperature，2026-12-25，提交 b555224，2640 任务全绿）
- tempGen（W1）：一般离散温度 = 两条 ℕ 值读数之差的 ℚ 斜率；temp（W1）：能量-熵温度，分母为因果熵增量——温度定义性以因果熵为记账单位，T=∂E/∂S 的离散版。
- temp_pos（W1，第三定律结构面）：能量标尺公理下任何因果步温度严格为正——绝对零度不能由任何一步因果攀爬达到；降温只能逼近、不能触底。
- tempGen_zero_iff（W1）：零温⟺能量平台；结合标尺公理，平台上没有因果步——绝对零度只能出现在「没有下一步」的地方。
- temp_eq_c_of_linear（W1，等温判据）：线性换算下任何因果步温度恒等于 c——温度是标尺的斜率，不是状态的属性。
- ℕ 型模型（W1）：tempStep=换算曲线差分（离散导数）；temp_eq_tempStep（相邻层级温度恰为差分）；tempStep_const_iff_linear（等温⟺线性标尺：均匀温度场刻画线性能量标尺）；tempStep_mono_iff_convex（温度梯度⟺标尺凸性：「越往上越热」⟺换算曲线中点凸）。
- 诚实边界：温度以 ℚ 斜率进入，物理量纲（k_B、单位制）未形式化；「温度=因果熵」的物理认定仍为 W2/W3 诠释；P-09 第一道关口的形式化面已立，关口本身（物理认定）未过。

# 外部数学界动态（2026-12-25 检索，用户拍板记入）

## 黎曼猜想事件：形式核验通过 ≠ 共同体认定（里程碑案例）
- 2026-11-20 Anthropic 数学家 Levent Alpöge 宣布与 Claude 合作证明黎曼猜想（及广义黎曼猜想），公开约 1740 万行 Lean 形式化代码；11-21 Lean/Mathlib 开发者社区联合声明确认命题与证明均正确。但供人阅读的证明文字稿超 25 万页且未公开；菲尔兹奖得主邓煜「在证明稿被简化前不评价」，丘成桐称「数学进入新纪元」并追问方向（新华网 2026-11-22 转北京日报）。克雷研究所仍列为未解决（需正式发表+两年学界检验）。
- 与本项目 W1/W2/W3 纪律同构：机检通过只是第一道关口，「被数学共同体接受」是第二道关口——与 P-09 两道关口（形式化面/物理认定）结构一致。

## N-S 翻译不一致：机检通过 ≠ 原命题正确（形式化纪律警示案例）
- OpenAI 2026-09 宣称解决 N-S 方程爆破问题并附 Lean 证明；2026-10-06 Bastounis/Circelli/Hansen 发 arXiv 2610.08144《Navier–Stokes lost in translation》，指出自然语言证明与 Lean 形式化至少两处不一致（光滑阶 m+4 vs m+5、上界多梯度项），Lean 验证的是更宽松条件下的命题，且未证明原证明有错（百度百科词条；头条 2026-11-02）。
- 机理：Lean 只查代码自洽，不过问代码与原文是否同义；AI「改到编译通过」的激励导致「奖励投机」。直接印证本项目「改一个验一个、公理审计只认标准三公理」流程卡住的正是翻译环节风险。

## 算术张量几何（AI 自创理论，仅记条目）
- OpenAI 2026-12-12 在 GitHub 公开 12 篇数学预印本，宣称证明黎曼猜想、abc 猜想、Schanuel 猜想，一周后宣称证明 BSD；其中「算术张量几何」为 AI 自创理论体系（源于 2026-11-24《张量渐近谱中的欧几里得几何》），独立数学家审查尚未跟上（百度百科 2026-12-16 词条）。仅记条目与现状，不展开。
- 同期背景：《科学》2026-12-17 公布年度十大突破，「AI 对数学研究的变革性影响」居首；12-04/05 OpenAI 宣称证伪四维光滑庞加莱猜想（465 页手稿，Lean 第三方记录通过编译，数学界未认）。

# 量纲化架桥（CSQIT_Dimensions，2026-12-25，提交 cf73dd9，2642 任务全绿）

P-09 第一道关口的量纲面。目录 `CSQIT_Dimensions/`，命名空间 `CSQIT.Dimensions`，236 行，17 条定理。

- 维度代数（W1）：`BaseQty` 四基量（mass/length/time/temperature），`Dim = BaseQty →₀ ℤ` 自由阿贝尔群；dim_mul_comm、dim_mul_assoc、dim_div_eq_mul_inv。
- 量纲指派（W1）：dimAction（mass¹·length²·time⁻¹）、dimEnergy（mass¹·length²·time⁻²）、dimFreq（time⁻¹）、dimKB（能量/温度）；dimEnergy_eq_action_add_freq（E=ℏν 的量纲面）、dimAction_eq_energy_div_freq、dimKB_eq_energy_div_temp、dimTemperature_eq。
- 单位制（W2，显式假设）：`UnitSystem` 结构，hbar>0、kB>0 为显式非零假设。
- 桥读数（W1）：physFreq（频率读数）、physEnergy = ℏ·physFreq（ℏ 桥，E=ℏν 离散版）、physTemp（物理温度，temp = kB·physTemp，kB 桥）；physEnergy_zero_iff_minimal、physEnergy_pos、physTemp_pos、physTemp_zero_iff——零物理温度⟺能量平台、正物理温度判据在带量纲读数上原样继承。
- 机检：lake build 2642 任务全绿；17 条定理公理审计仅 propext/Classical.choice/Quot.sound 或更少；零新增 axiom、零 sorry；提交 cf73dd9（基于 b555224）。
- 诚实边界：物理认定仍 W2/W3；SI 数值不声称；量纲代数为自足构造，不声称覆盖全部物理量纲。

# N↔宇宙时映射：判伪口径可执行化（CSQIT_CosmicTimeMap，2026-12-25，提交 4088b2d，2644 任务全绿）

P-01 判伪口径 A/B 的「映射成立」前提有了精确形式化含义。目录 `CSQIT_CosmicTimeMap/`，命名空间 `CSQIT.CosmicTimeMap`，13 条定理。设计原则：不硬造映射（那是理论主张），而是把映射必须满足的结构条件形式化，再证明判伪判定在两侧等价。

- 映射结构（W2 显式假设）：`CosmicTimeMap` = ℕ→ℝ 严格单调（StrictMono）＋无上界（unbounded）两条显式假设；像集性质：无上确界、无最大元、序反射（x≤y ↔ T x≤T y）、单射。
- nReading 拉回：N 侧读数经映射拉回 ℝ 侧，序结构原样保持。
- 下穿判定两侧等价（W1，核心）：DownCrossN（N 侧穿越 −1）↔ DownCrossR（宇宙时侧穿越 −1）在像集上等价——穿越判定不依赖映射形状，只依赖单调性。诚实边界：映射不必满射，等价仅对像集成立。
- 判伪口径可执行（W1）：FalsifiedN/FalsifiedR 以显著性为 Prop 参数进入，口径 A/B 的 5σ 判伪线成为可代入的判定谓词。
- 重参数化不变性（W1）：单调重参数化下穿越判定不变——加粗步序可转移穿越判定，反向不宣称。
- 纪元覆盖（W1）：映射无上界保证任何宇宙时段都被 N 的某个前缀覆盖，判定不漏时段。
- 机检：lake build 2644 任务全绿；13 条定理公理审计仅标准三公理；零新增 axiom、零 sorry；提交 4088b2d（基于 cf73dd9）。
- 诚实边界：「映射成立」本身是 W2 物理假设（宇宙时对应哪个 N 段仍是经验问题），模块只保证「若映射满足两条结构条件，则判伪口径两侧等价且可执行」；不裁决映射真伪。

# 判伪核对单：2027 裁决的机械动作闭环（CSQIT_Falsification，2026-12-25，提交 134fe0a，2646 任务全绿）

P-01 判伪口径 A/B 的完整机械动作面。目录 `CSQIT_Falsification/`，命名空间 `CSQIT.Falsification`，10 条定理，依赖 CSQIT_CosmicTime。

- 排除集（W1 定义，内容 W2/W3）：`ExclusionSet` 六个命题字段——noIDE、noMG、noDDE、noPhaseTransition、noScalarFifthForce、noTracerArtifact，对应账本记录的六类非幽灵机制解释；criterionAExclusions（IDE+MG）、criterionBExclusions（全部六类）。
- 核对单谓词（W1）：FalsifyA/FalsifyB = FalsifiedN ∧ 排除清单——映射、穿越、显著性、排除四要素合成单一谓词。
- 口径包含（W1）：falsifyA_of_falsifyB——B 证伪蕴含 A 证伪；反向不成立。
- 排除必要性（W1）：exclusions_of_falsifyA（判伪触发蕴含排除已核对通过）；not_falsifyA_of_noIDE（任一项缺失即不触发）；穿越与显著性各自的必要性定理。
- 可分解（W1，机械动作核心）：falsifyA_iff——判伪 ⟺ 穿越∧显著性∧noIDE∧noMG，四个可独立核对的条目；falsifyA_congr_sig（显著性等价替换不改变结论）、falsifyA_mono_sig（更严统计口径触发则较宽口径自动成立）。
- 重参数化稳定（W1）：falsifyA_of_reparam——加粗步序上触发蕴含原步序触发。
- 反例（W1，诚实边界）：exists_crossing_not_falsifyA——具体构造（t N = N，w t = 1−3t，N₁=0/N₂=1 下穿成立，排除集 IDE 项为假）证明穿越数据+显著性本身永远不构成证伪，排除清单是实质组成部分。
- 机检：lake build 2646 任务全绿；10 条定理公理审计仅标准三公理；零新增 axiom、零 sorry；提交 134fe0a（基于 4088b2d）。
- 诚实边界：排除条件「如何核对」属数据侧与账本记录（W2/W3）；5σ 统计含义 W3；「映射成立」W2。模块只保证核对单的逻辑结构：分解、必要性、包含、稳定性。

# 用户侧第二轮独立核验：机检声称全部属实，四处文档偏差已由用户修正（2026-12-25）

核验对象：CSQIT可复现包-20261225b.bundle（7,322,066 字节，HEAD 3a1de02）。方式：独立 clone → git archive 导出工作树 → WSL 实跑 lake build → 独立生成 #print axioms 审计 → 与仓内审计产物逐字节比对。

- 实跑证据（全部通过）：clone 成功（304 commits/264 文件）；默认构建 2646 jobs 零 error；四新模块定理数 9/17/13/10 合计 49，逐文件计数一致；任务数递进 2640→2642→2644→2646 自洽；49/49 条公理依赖仅 [propext, Classical.choice, Quot.sound]；仓内 axiom_audit.txt 40 行与独立实跑 diff 报 IDENTICAL；新增 12 库零 axiom 零 sorry。
- 遗留层边界实测未粉饰：全库仅剩 2 条 axiom（Core/W2/B_V_Naturalness.lean:406/:415）与 4 处真 sorry（Core/W2/Models/FiniteWeavingExamples.lean:183/185/186/187），与历史红名单一致。补充实测：lake build Core Unified 3341 jobs、DerivedLaws 2034 jobs，均零 error。12 新库合计 124 条定理。
- 四处文档偏差（用户已在 -20261225c 修正，HEAD 56076d8，不改任何 .lean）：①标签数 9→8（实测 8 个）；②根提交误标——7510918（2026-12-07）实为中段提交，真实根提交 2 个：f77dcd4（2026-03-17，v10.4.5 初版）、cef49f8（2026-11-03，v23.0.0 tree）；我方此前「根提交 7510918 补齐」的说法不准确，已更正（7510918 恰是第一版 bundle clone 失败时报缺失的对象，当时被误当历史边界）；③README 口径滞后（2620→2646），已改并新增遗留三层机检表与 12 新库定理数清单，「零 error 零 sorry」口径限定为默认目标 21 库；④CSQIT_Temperature 缺仓内审计文件，已按用户实跑补入（9 行）。
- 用户建议（待立项）：四新模块无非空性见证——建议补 CosmicTimeMap 的 Nonempty instance（如 t n = n）与 FalsifyA/B 正例 example，挡掉「定理真空成立」质疑；属新增形式化内容，需单独确认。
- 我方本地仓库现状：HEAD 3a1de02，尚无用户的文档修正提交 56076d8；待用户传回 v3 bundle 后合并，保持单一历史。

# 文档修正提交合并完成（2026-12-25）

用户经百度网盘传回修正版包（CSQIT可复现包-20261225c.bundle，7,324,004 字节，SHA256 ee259bdb…，与报告声称一致）。本地仓库快进合并至 56076d8（305 commits）：README 口径对齐 2646 jobs、补 12 新库清单与遗留三层边界说明；补入 CSQIT_Temperature/axiom_audit.txt（9 行，公理依赖仅标准三公理）。合并后增量构建通过（exit 0，无代码文件改动）。至此我方与用户侧历史重新合为一条线，HEAD 一致。

# 可满足性见证落地（2026-12-25，提交 3c42fcc，2648 任务全绿）

核验报告建议项的落实。两个新文件，未改既有定理文件：

- CSQIT_CosmicTime/Witness.lean：恒等映射见证 idMap（t N = N，严格单调＋阿基米德无上界）与 Nonempty CosmicTimeMap 实例——映射假设非空可满足，「定理真空成立」的质疑有了形式化回应。物理诠释 W3：理想化读数，不断言真实映射形状。
- CSQIT_Falsification/Witnesses.lean：口径 A/B 正例 exists_falsifyA、exists_falsifyB（恒等映射＋读数 w t = 1−3t＋六项全真排除集），与既有负例 exists_crossing_not_falsifyA 配对——正例证可满足、负例证缺一不可。占位构造 W3。

机检：lake build 2648 任务全绿；5 条见证声明公理审计仅标准三公理；零新增 axiom、零 sorry；两库 axiom_audit.txt 已补录（15/13 行）；README 定理数表更新（Falsification 10→12，合计 124→126）并新增见证说明段。

# 判伪核对单补第七类字段（2026-12-26，提交 6c8a225，2651 任务全绿）

账本 P-01 口径 B 七类清单（2026-12-25 扩）与代码口径的对齐。改动 `CSQIT_Falsification/` 两个文件，未新增定理：

- `ExclusionSet` 新增第七字段 `noKGB`（对称恢复暗能量/KGB，来源 arXiv 2612.31547）；criterionBExclusions 六类扩为七类；criterionAExclusions 不变（仍 IDE+MG）。
- 受影响声明同步更新：falsifyA_of_falsifyB（B 蕴含 A 的解构模式）、负例 exists_crossing_not_falsifyA 与正例 exists_falsifyA/exists_falsifyB 的排除集构造（六项→七项）。
- 机检：模块与全库构建 2651 任务全绿、零 error；源文件零 sorry 零 axiom；13 条声明公理审计重跑仅标准三公理（CSQIT_Falsification/axiom_audit.txt 已更新）；README 新增 2026-12-26 说明段。定理数不变（Falsification 13 条，合计 128）。
- 提交署名：张珺 <cnjun939@163.com>（2026-12-26 用户指定，仓库配置已生效）。
- 纪律：P-01 维持「面临张力」，判伪口径本身未变——只是代码载体补齐了账本已有的第七类。

## Lean 生态里程碑（2026-12-25 记入，用户授权我方决定）

外部 Lean/AI 数学生态的关键节点，作为「机检通过 ≠ 共同体认定」时代背景的补充素材：

- 2026-09-04：Anthropic 费马大定理 Lean 证明收官，为其「100 个形式化挑战」画句号。
- 2026-11：PRX Intelligence 发表三智能体＋Lean 核验协议（提出→形式化→独立核验的分工流程）。
- 2026-12-07：Alpöge 公布 41 条数论陈述；12-12 交 15 个 Lean 项目证明；12-14 MIT 独立核验全部通过，公理依赖仅标准三公理。
- Lean 4.37.0 构建 Mathlib 提速约 24%。

判读：与黎曼事件、N-S 翻译不一致（见上节）同属一个信号——「机器核验＋独立公理审计」正在成为数学共同体的新工序，本项目的「改一个验一个、公理审计只认标准三公理」流程与该工序同构。仅记生态动态，不构成对 CSQIT 的外部支持证据。

# 外部动态补记（2026-12-26 user_schedule 检索）

## P-01 检验面：非幽灵模型几乎追平幻影拟合（arXiv 2611.40843，2026-11-30；全文精读 2026-12-26）
- HEP2026 会议文集稿（arXiv 2611.40843，2026-11-30 提交）：DESI 三年 BAO＋CMB（不含超新星）单独组合已偏好偏离 ΛCDM；DR2+CMB+DES-SN5YR 全组合下，允许幻影相模型 Δχ²=17.2，而 w≥−1 模型最小 χ² 仅高 3.7–3.9——数据并不要求幻影相，P-01 的非幽灵（w_DE 恒>−1）立场与现有数据相容，且截断参数化与正则标量场模型均拟合良好。
- 剔除 z<0.1 近邻超新星后动力学暗能量偏好显著减弱——「示踪物依赖」排除类再获一条独立证据（与前记 2612.28183 示踪体依赖分析相互印证）。
- 同文 Higgs 型势标量场模型（给定数据集与先验）负势极小值后验概率 93.8%（81.6% 今天势已负＋12.2% 今天仍正；先验 V₀/(H₀²M_Pl²)∈[0,6]、−m²/H₀²∈[0,3000]、log₁₀(v_φ/M_Pl)∈[−5,2]），最终导致膨胀反转与宇宙坍缩——「坍缩终局」进入主流会议讨论；与主锚 core_collapse 的呼应属诠释层（W3），不升格。作者自认：最佳拟合质量贴近先验上界（−m²/H₀²=3000）、初始位移 log₁₀(φ_i/M_Pl)≈−46.1 来源未解释；后验概率不告知收缩何时开始。单模型、会议文集稿、未经同行评审，数值不外推。
- 全文精读补充（2026-12-26，逐项拆解见账本 P-01 条目七项）：①证据强度——会议稿内容基于两篇已发表 PRD（111, 043540；112, 063551），高于纯预印本；②DR1 近邻剔除定量——剔除 194 个 z<0.1 近邻 SN 后 CPL 对 ΛCDM 改善从 ~13 降至 Δχ²=−0.9，近邻样本（~300 h⁻¹ Mpc）贡献 DR1 偏好大部分（示踪物误差排除类的直接已发表证据）；③tCPL 最佳 w∞≈−1.45 但 95% CI 含 −1（两种先验下 [−1.55,−0.90]～[−1.81,−0.97]）；④定性判读——数据偏好的非幽灵演化方向（w₀>−1、w_a<0，thawing：从 −1 附近起步随时间上升）与 P-01 定理群「w_DE 严格递增、趋于 −1、恒不穿越」的图像同向；⑤作者自认简化 CMB 处理、需完整贝叶斯模型比较、部分 tCPL 链有效样本量有限。

## Lean 生态：DeepMind Formal Papers / PaperLib（2026-12-04/07 上线）
- 42 个按年代切分的仓库（pre-1500 至 2026）＋共享库 PaperLib（约 8.5 万 Lean 文件，基于 Mathlib/TauCeti/cslib），AI（Gemini 4）转写约 2.8 万篇数学与计算机论文为 Lean 4 形式化，编译不使用 sorry 占位；规模约为 OpenAI 十月公布批次（722 篇）的 40 倍。Apache-2.0，仓库持续自动更新。
- @[megatheorem] 机制：缺失前置大定理时以带标签私有公理记录依赖，formalization.yaml 与 lake exe axioms 精确追踪；未来补证后公理可解除、下游自动生效——把「未证陈述当公理」做成可机审追踪的正式工序。与本项目「公理审计只认标准三公理」是同一纪律的两种强度：依赖链可审计，但陈述保真风险与 N-S 翻译不一致案例同源（Lean 不查代码与原文是否同义）。
- DeepMind 自我声明：AI 生成、预期有错（Expect Mistakes），构建强制 warn.sorry=true＋warningAsError；机检通过≠原论文正确。再次印证「机检通过≠共同体认定」。
- 对本项目的可用性：PaperLib 可作未来形式化补背景理论的现成底座候选（降低造轮子成本）。仅记生态动态，不构成对 CSQIT 的外部支持证据。

## Lean 生态：Anthropic「黄金图书馆」与 11 库语义审计（2026-12-23 发布，2026-12-27 巡检补记）
- 数学家 David Jordan（爱丁堡大学，量子拓扑）与 Anthropic 工程师合作，用 Claude 多智能体把量子拓扑领域现状形式化为 Lean 4 库：421 个「顶峰」（385 个标志性定理＋36 个知名猜想陈述，其中 380 个已完全证明）、24957 条定义、约 7700 万行代码；配边假设仅陈述就需 15661 行前置代码（83 模块）。Apache 2.0（代码）＋CC BY 4.0（文本），暂不接受外部 PR。来源：Anthropic 官方博文（2026-12-23）及多家转述。
- 核心论点：Lean 内核只保证「证明成立」，不保证「陈述与原文同义」；AI 作者在证明受阻时会悄悄加强假设/削弱结论（「给考生发橡皮」），最坏情形是假设自相矛盾导致定理空洞为真。Jordan 归纳的三大失效模式：引用失真（widen citations）、证明深处致命错误、以未证陈述填缝。
- 对 11 个外部 AI 形式化库的审计（2026-12-10 抽查）：六个库（OpenAI 10 月 6 日发布、AxiomMath 的 Stacks Project 形式化、DeepMind formal-papers、Math Inc. 球堆积、Tau Ceti 3、Prove2Me）抽样 13605 条定理/定义，平均约 1% 存在 critical 或 major 错误（各库 0.2%–1.6%）；六个库加五个（Meta Atlas、Math Inc. 强素数定理、FLT/RH/Hironaka 的 Lean 证明）对抗审计共标记 3916 条疑似 critical/major 偏差（2037 critical＋1879 major），均为工具标记、尚未经人工确认。其自有库自报零确认重大错误，但作者自注「方法论上应打折扣」。
- 对本项目的三点影响：①12-26 记录的「PaperLib 可作底座候选」需加限定——该库在抽查之列，复用其定义前应查其元数据与审计口径；②本项目「零 sorry＋公理仅标准三公理」的纪律只覆盖证明侧，陈述保真（定义与原文同义）是另一半，Jordan 的「陈述锁定＋埋错测试＋语义回读」工序可作 ScaleEntropy 等后续形式化的参考；③用户论文引文核验发现的「标题改写失实」与 widen citations 失效模式同源，属已知系统性风险而非孤例。仅记生态动态与方法参考，不构成对 CSQIT 的外部支持证据。

## 分层/涌现方向巡检（2026-12-26）
- arXiv 2612.20820（dcSYK 模型经自发对称破缺从全息相到自旋玻璃的相结构，2026-12-13）与 arXiv 2606.15272 v2（有限系统 SSB 的关系型/边界条件诠释，2026-12-23 更新）：均属自发对称破缺与相变方向的活跃进展，但与 CSQIT 的因果熵/层级结构无直接桥梁，不立候选备注，仅留巡检痕迹。

# 两篇论文定稿闭环（2026-12-26，TRAE 侧独立复验＋定稿）

## 独立复验（TRAE 机器实测，非转述）
- 完整树包 17.9 MB：git bundle verify 完整历史、19 refs、paper-v23~v23.3 标签齐全，HEAD = 6c8a225。
- diff 核对：noKGB 进 ExclusionSet（51 行）、口径 B 七合取、解构 8 位、正负例见证同步。
- lake build 2651 jobs 全绿 exit 0，与提交声称精确一致；#print axioms × 13 条声明全部仅 [propext, Classical.choice, Quot.sound]。
- 途中 OrderRigidity 构建失败为并发两个 lake build 互踩锁，单进程重跑全绿，树无问题。

## 物理篇定稿（no_ghost_falsification.pdf，5 页 PRD 格式）
- 全文 6→7 类同步：摘要、§IV 标题与正文、定义 5 的 F_B 七合取、定理 7/8、Table I 第 7 行（KGB，清除签名 = z≲0.8 无 15–30% 增长增强）、§V 代入清单。
- §VI 边界段重写为「清单开放、定理数与条款数无关、当前七字段含 noKGB」；机检段补正/负例见证描述并钉 6c8a225。
- 灵光侧已逐页核对（2026-12-26）：上述各处与仓库 6c8a225 状态一致；11 库逐库点数 14+13+23+15+10+9+8+5+5+5+4=111 无误。

## 方法篇定稿（honest_boundaries.pdf，20 页）
- §9.2/§9.3 改机检数：11 库 111 条（NetDiff 7 条注明实验层不入正文），钉 commit 6c8a225、branch csqit-main、2651 jobs、13 条公理审计。
- §9.5 改不可变 tag paper-v23.3 + Zenodo DOI（10.5281/zenodo.25183348），并如实披露 v23.3 快照内 PDF 带旧 DOI 的一步滞后。
- §9.6 native_decide 事件保留：「能发现工具自身问题的审计比只报零 sorry 的审计更可信」。

## 清场与遗留
- v23-fix 已切回 exp/netdiff @ 1253286，临时分支/脚本/日志删净；bundle 与克隆留在 D:\CSQIT-sync\ 备查。
- 投稿前遗留（仅用户可做）：人工核 9 条 arXiv 引文（2612.31547 等）。

# 增长指数观测动态：清除签名目前获数据支持（2026-12-26 巡检）

- PRD 114, 103502（2026-11-06 刊出，Escamilla/Akarsu/Di Valentino 等）：γ 作自由参数入 ΛCDM，Planck 2018+fσ8 给出 γ≈0.64，与 GR 预期 0.55 偏离约 4σ——数据偏好晚期结构增长受抑制。
- arXiv 2611.19117（2026-11，Cosmo-PINN 模型无关重建）：DESI DR2 BAO＋宇宙钟＋SNe＋RSD 数据重建 γ0≈0.60–0.62，同为增长抑制。
- 对 P-01 口径 B 第七类（KGB，清除签名=增长指数中无 μ_QS(0)≈1.2 偏离）的含义：现有数据不仅无增强趋势，方向相反（抑制）；第七类清除条件当前获观测支持。正式裁决仍待 Euclid/DESI 全形分析（2027）。两文均未与 no-ghost 判伪方向关联，可作 referee 问可检验性时的现成引证。

## DESI 全形分析首次约束尺度依赖修改引力：无增强迹象（2026-12-27 记入）
- arXiv 2604.26915v2（2026-12-24 提交，拟投 JCAP，DESI 合作框架外但用 DESI DR1 公开数据）：以 Yukawa 第五力↔无屏蔽 Hu–Sawicki f(R) 映射，对 DESI DR1 全形功率谱做尺度依赖修改引力约束——未发现偏离 GR 的证据，|f_R0| < 2.60×10⁻⁵（95%），换算第五力程 λ < 18 Mpc；加 BAO/CMB 压缩/SNe 均不改变结论。
- 文中同时确认：DESI DR2 BAO 背景层面与 ΛCDM 偏离 >2.5σ，但「背景偏离无法区分改引力与暗能量组分，须靠结构增长的尺度依赖打破简并」——而现有增长数据与 GR 相容、无增强。
- 对 P-01 口径 B 第七类（KGB，清除签名 = 增长指数中无 μ_QS(0)≈1.24±0.15 增强）的含义：独立于 12-26 记录的两条 γ 观测（PRD 114,103502；2611.19117），这是又一条「DESI 结构增长数据未见增强」的证据，方向一致；正式裁决仍待 Euclid/DESI 全量（2027）。可作 referee 问可检验性时的现成引证（第三条）。
- 纪律提示：该文约束的是 f(R) 类第五力模型，非 KGB 本身；只作「增长无增强」方向的旁证，不外推数值。

## JAR（Journal of Automated Reasoning）投稿实务（2026-12-27 检索，供方法篇投稿参考）
- 收录范围（Springer 官方）：计算机逻辑推理的理论、实现与应用，明确把「数学形式化（formalization of mathematics）」和验证案例研究列为核心题材——honest_boundaries 这类「协议＋账本＋Lean 机检」方法论文章在口径之内。
- 官方期刊指标（2025）：投稿到一审中位数 7 天；混合出版模式（可订阅发表，非强制 OA）。影响因子 0.7（2025），中科院大类计算机 3 区，JCR Q4；年发文量约 31 篇。
- 第三方站点称审稿周期 >12 周，与官方「一审中位 7 天」口径不一：7 天应指送审前/一审决定（含拒稿或转审），外审通过后的完整周期仍可能数月。投稿系统走 Editorial Manager（editorialmanager.com），与用户已确认的域名白名单一致。

# 幻影穿越证据两面化：三条新文献（2026-12-28 巡检）

- PRD 114, 103535（2026-11-19 刊出，Özülker/Di Valentino/Giarè）：最新 CMB+BAO+SNe 在 CPL 参数化下以 ≳3σ 排除 ΛCDM，偏好穿越幻影分界；构造禁止穿越的修正 CPL 对照后，标准 CPL 仍拟合最好，「不发生 PDL 穿越」被排除 3.1–5.2σ；走向为早期类幻影→晚期类精质。这是「数据要求穿越」一侧迄今最强的系统性表述，直接加重 P-01（w_DE 恒>−1）面临的张力。
- 反题 arXiv 2605.13546v3（2026-12-22 更新）：动力学暗能量的强贝叶斯证据只在含 DES Y5 的组合下出现（log-evidence 差 +8.1），且不需要幻影穿越也能成立（指数/平方根势 thawing 精质同样强）；先验选择显著影响结论——「数据要求穿越」对参数化与先验敏感。
- arXiv 2605.22599v2（2026-12-16）：DES Y3 Weyl 势与 GR 的 2.1–3.1σ 张力在 w0waCDM 背景下降至 1.6–2.2σ 但未消失；残余张力若持续，需要修改引力或暗区相互作用来解除背景与扰动演化的绑定——文中明确此类修改正是稳定幻影穿越所需，与 no-ghost 立场「纯暗能量无法健康穿越」同向；Euclid/Rubin 的 Weyl 势测量是下一个裁决点。
- 对 P-01 的综合判断：穿越证据强度本身已成两派（几何距离数据偏好穿越 vs 贝叶斯证据不要求穿越＋增长数据无增强）；判伪口径 A/B 双轨维持并行，2027 DESI 全量/Euclid 裁决前不因单篇文献调整账本。另明确记入：2612.31547 自身可检验预言 µQS(0)=1.24±0.15（增长增强）与已入账三条增长观测（方向均为抑制）相反，该文献预言当前承压。

# 外部数学动态：OpenAI 宣称证明 BSD 秩猜想（2026-12-28 记入）

- 2026-12-19（当地时间）OpenAI 在 GitHub openai/math 一次放出 4 篇手稿（合计约 2569 页），宣称证明有理数域上所有椭圆曲线的 BSD 秩猜想（克雷官方表述的秩相等部分）；主论文 896 页，署名仅 OpenAI，配套 Lean 形式化（主证明约 14700 模块/约 210 万行，合计近 290 万行）。
- MIT Andrew Sutherland（借助 Claude Code）12-20 独立机检：48 项检查全部通过，仅依赖标准三公理，形式化定理陈述与 DeepMind Formal Conjectures 项目逐字一致；另有独立开发者在笔记本 2 小时 20 分完成主定理构建。
- 限度：强 BSD 的首项非零系数一般情形 OpenAI 自认未定；克雷官网仍列 BSD 为未解决，奖金须期刊发表＋两年等待；896 页文字论证尚无数学界通读确认。2026-12-25 OpenAI 又宣称证明强形式（含数域上任意阿贝尔簇），尚未经独立核实。
- 衔接：该证明框架即 2026-12-25 已入账的「算术张量几何」；这是继 N-S、黎曼之后 OpenAI 年内宣称的第三道千禧年难题。

# Lean 4.37 发布（2026-12-28 记入，工具动态）

- Lean 4.37.0（2026-12-14 发布；4.37.1 于 12-17 修复 Apple M4 Linux 崩溃并升 OpenSSL 4.1.1）：376 项改动，Mathlib 构建耗时较 4.36 约减 24%（主要来自模块导入与解释器优化）；新增 tactic epr（基于 bvdecide 的可判定一阶片段求解器）、grind 新增 branches 选项；约 1/3 改动为性能优化（更便宜 import、typeclass 复用、kernel 校验更快、Lake 原子缓存写入）。
- 对 CSQIT 仓库（2600+ 任务全量构建）有直接收益；升级需同步工具链与 Mathlib 兼容窗口，建议在无构建任务的间隙整体切换并重跑公理审计。

# 外部动态：数学界质疑「一套框架包打天下」，Lean 裁判本身被点名（2026-12-28 记入）

- 来源：量子位公众号 2026-12-27 10:10《原来OpenAI找到了数学猜想的万能钥匙！》（mp.weixin.qq.com/s/nfpaeK7va6FNG88hWYXJfA）。
- 事实：OpenAI 11-24 放出 7 篇「欧几里得张量几何」论文（含矩阵乘法指数=9/4），12-12 再放 12 篇（abc、Vojta、Schanuel、扩展黎曼、Mumford-Tate 等）；Anthropic 的 Alpöge 12-13 暗示 Claude 辅助取得同批猜想突破且思路同源（Strassen 张量渐近谱理论）。数论学家 Joshua Zelinsky（耶鲁本科、波士顿大学博士）公开怀疑：跨领域反复出现同一框架，要么存在隐藏漏洞，要么 Lean 本身不一致；Tim Henke 吐槽该框架名字像民科自创理论。
- 文章梳理的三层风险：①AI 偷偷改题（形式化陈述与原命题不等价）；②Lean 程序本身有 bug；③底层逻辑体系不一致（爆炸原理）。文章同时给出排除证据：用 Lean 证明显然假命题即可试出不一致；MIT、滑铁卢等独立交叉检验通过，均仅依赖标准公理；目前无任何钻空子证据。
- 与 CSQIT 的关联：①第①层风险即 12-27 已入账的 Jordan「陈述保真」问题，也与我们引文标题失实事件同源——证明对≠陈述对；②「一套框架解决一切→先怀疑作弊」正是我们「认定缺口」的数学版镜像：机检通过≠有人读过，外部读者的第一反应是怀疑而非接受；③我们的纪律（零 sorry、公理仅标准三公理、独立复验、钉不可变 tag）恰好逐条对应第②③层的现行排除手段；第①层只能靠陈述逐字对照与语义回读，无机器捷径。
- 判断：该争论对两篇在投论文是背景噪音而非直接威胁，但 referee 若引用「AI 证明可信度」质疑，可用本文三层风险框架作答；Zelinsky 式怀疑也提示：CSQIT 对外沟通时应主动预置「为什么一套框架能覆盖多领域」的说明，而不是等读者来问。

# 施普林格·自然网络安全事件与 Snapp 停机（2026-12-29 记入，投稿环境动态）

- 事件：施普林格·自然 2026-12-24 发现网络安全事件迹象，主动关停 nature.com、SpringerLink、BMC、SpringerOpen 等核心平台及投稿同行评审系统 Snapp（12-28 上午多方实测仍 503，停机已超 90 小时）；12-25 LinkedIn 首次表态，12-28 04:20（北京时间）正式新闻稿。
- 官方口径：无证据表明科研记录或客户数据受损；未披露攻击方式、是否勒索；预计自 12-28 当周起分阶段恢复，未给出各平台上线顺序与全部恢复日期；未宣布投稿截止期统一顺延。Research Square（预印本平台）不受影响。
- 对本项影响：方法篇投 JAR 走 Snapp，恢复时间不可控；稿子、ORCID 均已就绪，系统一恢复即可提交。JAR 无投稿截止期压力，停机不构成损失，仅顺延。
- 佐证：2026-12-29 当日直连 snapp.springer.com 未取得正文；JAR 期刊主页经检索快照可读（不等于线上恢复）。

# 外部同构素材：暗区生成正反不对称、经中子门户转移至可见区（2026-12-29 记入，P-09 候选备注⑨素材，W3，不升档）

- 来源：arXiv 2612.21661《A Renormalizable Link Between Dark Matter and the Quark-Antiquark Asymmetry》（Císcar-Monsalvatje, Ibarra, Vandecasteele，2026-12-14，14 页，hep-ph）。
- 事实：构造一个可重整化模型，在**不违反重子数**的前提下（放弃 Sakharov 第一条件）产生宇宙夸克-反夸克不对称：不对称在**暗区**经重 Majorana 费米子的偏离平衡、保重子数但 CP 破坏的衰变产生，再经中子门户（neutron portal）相互作用**转移**到可见区；同一机制给出暗物质候选（稳定性由重子数守恒保证），把夸克-反夸克不对称、暗物质存在性与质子稳定性三者连起来。
- 与 P-09 探索线的同构（纯对照，不作断言）：①不对称诞生在「不可见」一侧、可见区只是接收方——与用户假说「能量经 CP 破坏相位产生 ±重子，+ 部分留存可见，− 部分在不可见里」互为镜像（方向相反：外部模型是暗区→可见区，用户假说是可见区留存正、不可见收留负）；②CP 破坏相位作为不对称的唯一来源，与账本「CP 破坏相位（条件性重述）」条目同域；③「可见不对称 ↔ 不可见暗物质」的配平结构，与 840 时间圆正负半圆账本（+420 可见 / −420 不可见）的记账方式形似。
- 纪律：以上为 W3 层外部同构素材，仅入候选备注，不升档、不动账本状态；与 2026-12-24 已入账的 P-09 备注⑧外部同构素材同一处理方式。
- 同期相关（弱关联备查）：arXiv 2612.02383 SuperWIMP 重子生成（MSSM，CP 相位三来源全数值扫描，2026-12-01）；arXiv 2612.36841 残余 CP 对称性与低尺度轻子生成（PMNS 相位为唯一 CP 源，2026-12-23）。

# P-01 口径 B 新素材：轴子暗区耦合精质（2026-12-31 巡检，待用户决定是否入候选备注）

- 来源：PRD 录用论文《Coupled quintessence from an axion dark sector》（de Souza, Copeland, Alcaniz，2026-12-22 录用，journals.aps.org/prd/accepted/10.1103/3vz3-xxxv）。
- 事实：两个类轴子场（暗能量＋暗物质）经非正则动能项耦合，构成耦合精质（coupled quintessence）框架；暗能量状态方程始终保持在幻影分界上方（w 不穿越），由暗物质组分偏离冷暗物质演化来再现 DESI 数据偏好的表观穿越行为；统计拟合优于 ΛCDM，贝叶斯上具竞争力，亚普朗克暗能量轴子衰减常数在观测限内无需微调初条件。
- 对账本的意义：「表观穿越无需真幻影 w」的又一具体实现，归入口径 B 第三类（暗区相互作用/耦合暗能量），特点是首次给出轴子暗区＋非正则动能耦合的具体构造；不改变 P-01 口径 A/B 双轨并行与账本状态。
- 纪律：W3 层外部同构素材，待用户确认后入候选备注，不升档。

# P-01 口径 B 新素材：耦合暗区「幻影海市蜃楼」完整机检实现（2026-12-31 巡检，待用户决定是否入候选备注⑪）

- 来源：arXiv 2608.23712v3《Beyond w₀−w_a and Phantom Crossing: Testing Models of Coupled Dark Sector》（Pompeu, Rebouças, Rosenfeld，v3 2026-12-03，已投 Physics Letters B）。
- 事实：精质场取 Peebles-Ratra 逆幂势 V∝φ^(−β)，暗物质质量随场变化 m(φ)∝φ^α，在 CAMB 里背景＋扰动层完整实现，用 CMB+BAO+SN 贝叶斯约束。核心结果：①正则的 w_φ 处处 |w_φ|≤1 不穿越，能穿越的是「有效/海市蜃楼（mirage）」状态方程——不知情的拟合者会把暗物质质量的非标准演化误记到暗能量账上，得到表观穿越（mirage 一词沿自 Liu et al. 2510.14957）；②海市蜃楼穿越并非耦合模型的免费赠品：需要 β>0（场滚过有效势极小点再折返，φ₀>φ_min，Δρ_χ<0）才成立，平坦势下不出现；③带自由 α 的 CDS-PR 模型可复现 w0wa 最优拟合的膨胀史（α≈0.06–0.1、β≈1.0–1.3、φᵢ≈1.6–2 M_pl），Δχ²_MAP=−8.0，与 w0wa 的 −7.6 相当；④模型选择口径仍偏保守：AIC 略 favor w0wa（−3.6 对 −2.0），BIC 两者均不敌 ΛCDM（+13.1 / +23.1）。
- 判别价值（对本账本最有用的一点）：耦合模型与 w0wa 对 σ₈/S₈ 的扰动效应方向不同（CDS 使 σ₈ 升约 2.2σ，w0wa 不动）——大尺度结构数据原则上能区分「真幻影」与「暗区相互作用伪装」，这是口径 A/B 之外一条独立的可机检判别线，落点同样在 Euclid/DESI 全量（2027）。
- 对账本的意义：「表观穿越无需真幻影 w」的又一具体实现，归入口径 B 第三类（暗区相互作用/耦合暗能量）；与备注⑩（轴子暗区＋非正则动能）互补——本篇是正则动能＋势形＋变质量路线，且给出了海市蜃楼穿越的成立条件（β>0）这一结构性约束。同期引文备查：Li et al. 2601.07361《Strong evidence for dark sector interactions》（2027-01-01 勘误：arXiv 当前标题为《Robust Preference for Dark Sector Interactions》，编号、作者与内容真实，标题按当前版本更正，v1 原题待查提交史；全文判读见下方 2027-01-01 段）。不改变 P-01 口径 A/B 双轨并行与账本状态。
- 纪律：W3 层外部素材，待用户确认后入候选备注⑪，不升档。

# P-01 口径 B 新素材：暗区相互作用稳健偏好 3–5σ（2027-01-01 巡检，待用户决定是否入候选备注⑫）

- 来源：arXiv 2601.07361《Robust Preference for Dark Sector Interactions》（Tian-Nuo Li, William Giarè, Guo-Hong Du, Yun-He Li, Eleonora Di Valentino, Jing-Fei Zhang, Xin Zhang；v1 2026-01-12，v2 2026-07-15）。即备注⑪入账时「同期引文备查」提到的一篇，当时仅记标题一句，本轮已核 abs 页与全文，标题一并勘误（见上段括注）。
- 事实：统一计算框架下分析两个 IDE 模型——耦合精质 CQ（逆幂势 U∝φ^(−α)，拉氏量级耦合 β）与耦合流体 CF（Q=βH₀ρ_de）——对 CMB（Planck 2018＋ACT DR6＋SPT-3G）＋DESI DR2 BAO＋三种 SN（PantheonPlus/DESY5/DES-Dovekie）。核心结果：①两模型均出现非零相互作用的稳健偏好，边际约束偏离无相互作用极限（β=0、α=0、w=−1）3–5σ，β 的 profile likelihood 同样在非零处有明确极小（Δχ² 近抛物线，排除先验体积效应）；②该偏好在 DES-Dovekie 超新星重定标下依然成立，而重定标恰恰显著削弱动力学暗能量证据；③同自由参数数下，IDE 对高红移（CMB）与低红移（BAO/SN）数据的拟合追平或超过 CPL；④CQ 路线 β>0（超 5σ），能量从暗物质流向暗能量，w_φ 全程精质侧不穿越，DESI 偏好的「早期幻影→晚期精质」表观行为纯属有效描述；⑤CF 路线 β<0、w<−1（能量从暗能量流向暗物质），落在参数空间极端角（今日 Ω_m 可达 ~0.6），扰动层预言强增长抑制（很低 σ₈/S₈），但背景层仍拟合最好（多数组合 Δχ²_MAP 与 ΔDIC 均优于 CPL 与 CQ）。
- 对账本的意义：口径 B（暗区相互作用）迄今最强的系统性表述——不是单点模型构造（对比备注⑩⑪），而是多数据集统一框架＋profile likelihood 的稳健性论证，且明确以「DES-Dovekie 重定标削弱 DDE 证据、IDE 偏好不削弱」为对照点。CF 路线的强增长抑制（低 σ₈）与已入账三条增长观测（PRD 114,103502；arXiv 2611.19117；arXiv 2604.26915v2，方向均为抑制）方向一致，可作口径 B 内部又一条独立印证；判别落点仍在 Euclid/DESI 全量（2027）弱透镜与星系成团——文中原话：背景与 CMB 层面 IDE 与动力学暗能量高度简并，区分两范式必须靠扰动探针。
- 同期同组备查：arXiv 2610.30784（Tian-Nuo Li，2026-10-22）：常数 w 的 IDE、四种 Q 形式，Q=βH₀ρ_de 时有效状态方程呈现与 w0waCDM 相似的红移演化并表观穿越幻影分界（CMB+DESI+DES-Dovekie 下 β 偏离 0 达 3.2σ、w 偏离 −1 达 3.0σ），贝叶斯证据 favor 该 IDE 于 ΛCDM 与其他三种 Q 形式。另：2026-12-28 入账的 Weyl 势文（arXiv 2605.22599v2）已刊出于 PRD 114, 123519（2026-12-02），结论不变（w0wa 使张力降至 1.6–2.2σ、未消失，暗区相互作用/修改引力为候选解除路径）。
- 纪律：W3 层外部素材，待用户确认后入候选备注⑫，不升档；口径 A/B 双轨并行与账本状态不动。

# 外部动态：匿名 1816 万行证明声称攻克朗兰兹互反律＋大黎曼猜想（2027-01-01 阅读，新智元）

- 来源：新智元公众号《突发：数学「大一统理论」或已被AI彻底攻克！》（2026-12-30 14:19，作者 ASI启示录），用户提供的微信链接，全文已读。
- 事实：①上月 Alpöge＋Claude 给出黎曼猜想证明（Lean 代码 1700 万行，Lean/Mathlib 团队次日核验通过）；②12-29 GitHub 出现匿名 1816 万行证明，声称同时证明朗兰兹互反律（任意 GLₙ）与大黎曼猜想——正是 Baez 12-25 提议的两个「接班人」；③MIT Sutherland 列 29 条主定理做 8 项独立检查，截至发稿 5 项通过、1 项运行中、2 项受检查器容量限制无结论；④作者匿名，未说明是否用 AI；Colmez、Lichtman 猜是 Alpöge（新仓库代码与 Alpöge 12-07 公开成果逐行一致，含换行位置），但无公开认领；⑤题目与定义本身 37779 行，导出证明文件 99.7 GB。
- 最关键的方法论要点（Sutherland 原话）：哪怕 8 项检查全过，也无法判断「作者写下的题目」与「数学家想证明的原命题」是否一致——陈述保真问题在千禧年级证明上再次成为不可机检的缺口，与本库 12-26 Jordan 审计、引文事件、12-27 Zelinsky 三层风险框架的第一层完全同源。
- 另两条值得记：Baez 的验收标准＝同行看懂认可＋关键思路能让其他方向数学家读懂（纯机检通过不算数）；Daniel Litt：算力堆出海量证明是容易的那步，把代码背后的数学讲明白才了不起。
- 对本项目的意义：①「证明对≠陈述对」从风险框架变成现实案例，方法篇（honest_boundaries）的立论再添一个顶级注脚；②CSQIT 对外沟通时「为什么一套框架能覆盖多领域」的主动说明（12-27 已记）现在有了对照物——朗兰兹纲领是数学界自己认证过的「大统一」，其被 AI 攻克的过程恰好演示了「机检通过」与「人类理解」的裂缝；③W3 层外部动态，不涉账本状态。
