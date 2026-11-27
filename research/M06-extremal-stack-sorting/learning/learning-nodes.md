## 二、从结论倒推知识依赖

**先从黑板右端往回读。** 要证计数，先取得逐点逆映射（K14），它需要商词追加和删除（K11）以及两种时间的对应（K13）。K11 来自子词末段的刚性，依赖双向递归（K10）。要认出递归，须同时掌握“中点首字决定时间”（K07）和“中点首字迫使此前每个首字为高”（K09）。K07 靠后缀捕获、位移与永久就位（K04–06）；K09 靠活动前缀的削减。两支只在明确的中点条件处汇合。要把“正好用满上界”读成“所有输入中最慢”，还需有达到上界的输入（K12）。结构结论取 K11 的首尾信息，再经 K13–15 解释为普通值。Lean 的导入顺序允许先定义语法，再证明它恰好描述机器，授课不必照文件排列。

下表的“核心”表示答辩应能重建一般论证，“操作”表示应能独立推演并解释定义，“复核”表示形式化或复现路线须掌握。它们与第七节的问题严重度分开。手算和证明列均是可交给学生的具体要求。

| 节点／中英术语 | 直接先修 | 在证明中的用途 | 纸面或 Lean 锚点 | 优先 | 手算要求 | 证明要求 |
|---|---|---|---|---|---|---|
| K01 经典子序列模式、贪心栈／classical pattern, greedy stack | 全序、子序列、后进先出 | 从原问题恢复一次变换 | §1；ClassicalGuardAudit.legal_push_iff，ZhangOriginal.pass_agrees | 操作 | 从栈顶寻找一个禁三元组，逐次弹出并重试同一输入 | 旧栈合法时，新禁型必含新顶；其下两互异较大值恰成 123 或 132 |
| K02 有限动力系统、暂态／iterate, transient, periodic orbit | 函数复合、有限集 | 定义最大值、首次、周期三种量 | §1；ZhangOriginal.FirstAt、MinimallySorted | 核心 | 画 123 的轨迹并分开标入环与首次重复 | 入环后一直在环上；全体最早共同入环时刻等于最大首次入环时间 |
| K03 多重集、合并高秩、因子映射／multiset, coalescing ranks, factor map | K01、按重数计数 | 在较小字母表上追踪低秩 | 引理 2.1；HighFactor.factor_buffer、iterate_factor | 核心 | 同步追踪 45312 的两个栈，数清延迟的 $H$ | 高输入不能弹出较早的低输入；在下个低字或最终清栈时对账，再对趟数归纳 |
| K04 左至右极小元、载字、块／left-to-right minimum, carrier, record block | K01、K03 | 把一个长后缀的一趟化为式 (1) | 引理 3.1 第一部；RecordSuffix.block_transition | 核心 | 在 HHH231H 中标出两块和可作载字的低字 | 新纪录清到栈底，载字能入栈，下一纪录或清栈按载字、纪录输出 |
| K05 捕获与完全捕获／capture, full capture | K04、归纳 | 第 $t$ 趟后捕获最小 $t$ 个字；保证前缀非空 | 引理 3.1 第二部；capture_step、full_iter、full_pass | 核心 | 选定后缀并重分块，标明新出现的纪录 | 分 $j=t+1$ 已在后缀、在前缀且非首、恰为首字；证明旧纪录保持且没有遗漏必要的前导载字 |
| K06 右距、就位与永久性／right distance, settled slots, permanence | K04–05、位置算术 | $j$ 个小值的稳定上界；末字高时省一趟 | 引理 3.2；RecordMotion.motion，TargetPositions.settle_step，MidpointTime.full_convergence | 核心 | 标出带载／空载纪录和载字的位移 $0,-1,-2$ | 用纪录保持性向前追溯仍为载字的元素；归纳先固定较小槽，再安放 $j$，另证 $1H$ 的加速起点 |
| K07 中点等价／midpoint criterion | K02、K05–06 | 把最坏时间化为一次读首字 | 定理 2.2，证明在 §3 末；ExtremalTime.max_iff_midpoint | 核心 | 分别标时刻 $k-1,k,2k-1,2k$ | 区分首字 $H/k$ 两支；用加速上界或右距下界，并用永久性排除更早到达 |
| K08 逆序 West 映射、最小笛卡尔树后序／order-reversed West map, min-Cartesian tree postorder | K01、递归、唯一最小元 | 高底占用一个较大项，余栈降为 $F$；树给形式化实现 | §4 式 (2)；StackMachine.actual_one_split、actual_one_west、actual_west_reduction | 核心；树为复核 | 对 $H32$ 同时用栈及以最小元为根的树求后序 | 分解 $F(LmR)=F(L)F(R)m$；相等可叠，$F(H^b)=H^b$ |
| K09 活动前缀、高底／active prefix, high anchor | K01、K03、最小元、计数 | 由末次低首推出此前各趟为高首 | 引理 4.1；StackMachine.guarded_prefix，PrefixPruning.prune、too_few_lows | 核心 | 写出边界字，计算一次去掉几个低、几个高 | 低首导致额外少一个低或直接耗尽；即使后来高前缀每趟损一位，中点仍有高，矛盾 |
| K10 递归语言与同步／recursive language, shared active prefix | K07–09 | 从实际轨迹识别所有极端词，并反向生成 | 推论 4.2；ExtremalStack.Extreme，PrefixPruning.actual_midpoint_iff | 核心 | 把 $HH321HH$ 降为五字子词，再降为三字子词 | 在母词第一趟和子词第零趟建立共同前缀；两个方向分别从有高首的一侧推进到最后的低首 |
| K11 末段刚性、追加与删除／forced suffix, append–delete bijection | K08、K10、对所有长度同时归纳 | 唯一定出 $1H^h$ 并证删尾仍极端 | 定理 5.1；ExtremalStack.right_input、append_high、delete_high，MaximalBijection.maximal_delete | 核心 | 比较母子词的 $h=N-2k+1$；加一字后重算 | 从子词以 $2H^h$ 收尾推出 $R=H^h$；分别把加、删传给子词并证明互逆 |
| K12 达界见证／extremal witness, sharp bound | K07、K08、K10 | 将普遍上界识别为确切最坏时间 | §4 末；MaximalWitness.staircase、exact_worst_time | 核心 | 写 $k=1,2,3$ 的阶梯词 | 证明 $H^{k-1}k\cdots1H^h$ 的子词同型、直到基例，并给普通提升 |
| K13 目标纤维、循环轮换／target fibre, cyclic rotation | K02–04、K06–07、普通秩互异 | 将商词首次到靶转回普通首次入环 | §5 末；PeriodicTargets.mark_formula、target_iff_periodic | 核心 | 目标 32415 连作三趟，记录高标签次序 | 限制到自然截断，前缀长一或二，故高标签左轮换；反向用正周期的大倍数及永久性 |
| K14 标准化、插秩与双射计数／standardization, rank insertion, bijective enumeration | K03、K11–13；集合乘法原理 | 保持低秩，证明偶长全覆盖、唯一、乘数 | 定理 1.1；OrdinaryBijection.insert_injective、raw_delete，ZhangOriginal.standardized_prefix_iff | 核心 | 插非最大秩，删后闭合缺口；另验 $m=1$ | 写出两方向与互逆；说明 $m,\ldots,2m$ 有 $m+1$ 个，或用两种提升阶乘交叉核对 |
| K15 奇偶阈值、带符号循环下标／parity threshold, signed cyclic index | K02、K11–14、模运算 | 定位 1、首尾高秩及例外的量词 | 定理 1.2；ZhangStructure.zhang_conjecture_4_3，ZhangOriginal.valueAt、structure_all_iff | 核心 | 将 $-1$ 在 $N=2$ 时归位；区分“存在反例”和“每个都错” | 从 $h=2,3$ 和 $k+1$ 得位置与阈值；逐长处理 1–4，防止把必要条件反推 |
| K16 形式规格、枚举完备性与无重／formal specification, completeness, no duplicates | K01–02、K10–15、列表与命题 | 说明程序、列表长度和原猜想间每一层对应 | §6；ZhangCounting.permutations_complete、permutations_nodup、zhang_conjecture_4_4；ZhangOriginal.count_even、last_rank_bijection | 复核 | 将 $m=3$ 的纸面末秩范围翻成零基；定位普通输入的声明 | 说明多重集相等、两种 pass 相等、首次时刻等价、枚举无重为何各自必要；解释有限穷举的覆盖范围 |

**纸面和源码的参数字典。** 纸面低字 $i$ 对应 `low (i-1)`；普通排列的每个值在 Lean 都是某个 `low z`，即使它投影后成为 `high`。纸面 $C_k$ 对应列表逐字映射 `clip (k-1)`（$k\ge1$）；`Bag j k s` 指从零基秩 $j$ 起连续 $k$ 个低字各一次，另有 $s$ 个高字。自然截断处令 $r=k-1$，`Size n r` 的 $n$ 在奇长为 0、偶长为 1。\(\texttt{Extreme}\ h\ j\ r\) 中 $r+1$ 是低字数，递归时以 $j+1$ 提高最低标签，等价于纸面将剩余低字各减一。`rightDist` 从右端零起，纸面第 $i$ 个低秩的目标右距为 $2i-1$。`valueAt` 将纸面位置 $p$ 转为数组下标 $(p-1)\bmod N$，再返回一基值。

