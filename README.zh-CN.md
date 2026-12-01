# Project Prometheus 开放研究档案

[English](README.md) · [英文论文 PDF](research/M06-extremal-stack-sorting/manuscript/paper.pdf) · [中文教材与快速导读](research/M06-extremal-stack-sorting/learning/) · [v1.0.0 发行版](https://github.com/Ts1ngyun/123-132-Avoiding-Stack-Extremality/releases/tag/v1.0.0)

本项目由人类发起、选择课题、制定验证要求和管理研究。AI 承担证明探索、形式化、计算、内部审查和写作。公开档案把论文、Lean 证明、独立计算及复核记录放在一起，供读者检查和引用。

## M06 的结果与归属

将排列反复送入避开经典模式 123 和 132 的栈。把 n 阶中首次进入周期最晚的排列收在集合 Mₙ 中。对于每个正整数 m，偶数阶的极端排列数量恰是前一奇数阶的 m+1 倍。具体做法是选择 m 到 2m 中一个末项秩，把不小于它的旧值加一，再附上该末项。每个新排列有且只有一个来源。按原文的循环下标，结构猜想 4.3 对该阶所有极端排列成立的正阶恰为 1 和全部至少为 5 的阶数。[Zhang 原论文](https://arxiv.org/abs/2405.01854)

Shivam Patel 的公开证明已经给出计数公式、末项双射及普通排列的中点判据，主要结构也可由其论证推出。这里记录的是合并高秩后如何保持全部输入的迭代行为、怎样在商词上递归识别极端性，以及如何用 Lean 对字面栈规则上的结论作内核验证。一般奇数阶计数的闭式仍未由本项目给出。[Patel 的公开解答](https://mathdb.com/p/362948/enumerative-conjecture-for-minimally-sorted-permutations)

TruReTuring 在 2026 年 9 月已经公开记录了 4.3 的小阶失败及对 4.4 的有限检验。小阶现象也有这项先作。[当时的计算记录](https://github.com/the-omega-institute/trureturing/issues/7333#issuecomment-5759660114)

## 核查与引用

安装 Lean 4.19.0、Python 3 和 C++17 编译器，在根目录运行 `python3 scripts/verify.py`。一般定理的保证来自证明。有限枚举用于核对实现与表格。[复现说明](REPRODUCIBILITY.md) · [审查记录](research/M06-extremal-stack-sorting/reviews/) · [查新记录](research/M06-extremal-stack-sorting/originality/) · [GitHub Actions](https://github.com/Ts1ngyun/123-132-Avoiding-Stack-Extremality/actions)

内部 AI 审查已记录，尚无外部人类数学专家审定的凭据。项目发起人没有声明已亲自完成全部数学审查。[贡献说明](AI-CONTRIBUTIONS.md)

alphaXiv AI Track 状态为待本人确认提交。当前可引用 Project Prometheus（2026），*A quotient-word proof and Lean verification of extremality for the (123,132)-avoiding stack*，v1.0.0。[固定版本](https://github.com/Ts1ngyun/123-132-Avoiding-Stack-Extremality/releases/tag/v1.0.0) · [BibTeX](citation.bib) · [CITATION.cff](CITATION.cff) · [许可证](LICENSE)

## 第二阶段 · 实证软件工程

[CI Retry Evidence（CI 重试证据）](https://github.com/Ts1ngyun/CI-Retry-Evidence) 是该课题的独立仓库，研究归档测试报告可以支持哪些选测策略比较。[固定版本与引用](https://github.com/Ts1ngyun/CI-Retry-Evidence/releases/tag/v1.0.0)。
