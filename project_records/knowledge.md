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

## Lean 生态里程碑（2026-12-25 记入，用户授权我方决定）

外部 Lean/AI 数学生态的关键节点，作为「机检通过 ≠ 共同体认定」时代背景的补充素材：

- 2026-09-04：Anthropic 费马大定理 Lean 证明收官，为其「100 个形式化挑战」画句号。
- 2026-11：PRX Intelligence 发表三智能体＋Lean 核验协议（提出→形式化→独立核验的分工流程）。
- 2026-12-07：Alpöge 公布 41 条数论陈述；12-12 交 15 个 Lean 项目证明；12-14 MIT 独立核验全部通过，公理依赖仅标准三公理。
- Lean 4.37.0 构建 Mathlib 提速约 24%。

判读：与黎曼事件、N-S 翻译不一致（见上节）同属一个信号——「机器核验＋独立公理审计」正在成为数学共同体的新工序，本项目的「改一个验一个、公理审计只认标准三公理」流程与该工序同构。仅记生态动态，不构成对 CSQIT 的外部支持证据。
