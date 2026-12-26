# 第 30 步三点障碍普查 / Step 30 triple obstruction census

本协议只考察已冻结的 coverage-barrier-2026-12-23.geometry.json.gz 中最后一步的原始面接触。
共享几何导出与已核查的面编号，本次不重新证明嵌入。S0=1，S1=2 固定。
S2 到 S12 中按原顺序任选三点，共 11×10×9÷6=165 组。对每组按字典序穷举
4×4×4=64 种实名颜色，共 10560 项，无抽样、无随机种子、计算前不取商。
所给的 S2=1、S10=2、S12=1 作为预先指定的对照。所有状态都是假设承诺。
能否由在线算法的选点和落名顺序到达不在本轮判定范围。

Run python scripts/icosahedral_census.py prepare, then produce, then check.
Each phase creates fresh files only. Before production freeze source, protocol, geometry,
upstream plan and the ordered input list by SHA-256. The producer uses reduce_width with
default limits on each query, including immediate pin conflicts. It first tests width 3
after pins, then tries up to three additional sites in increasing size and raw order,
at most 4096 probes and 50000 search states per elimination. Sum all labelled branches
on the first covered cut. Seal all records before independent checking. Per phase allow
up to 450 seconds. Missing seals or interrupted checks are incomplete. Unknown or uncovered
statuses are never interpreted as unsatisfiability.

The offline checker replays every covered and failed elimination certificate, then compares
counts and witnesses with all anchor-compatible solutions found independently by DFS on raw
separator lines, in S2 through S12 order, pruning exactly conflicts with earlier endpoints.
Limit DFS to 6000000 visited partial assignments. Keep the complete word list. For each
triple count its matching words. Partition into extendible, impossible already at one site,
impossible at a pair despite all singleton supports, and jointly impossible despite support
on every pair. Keep witnesses for the latter pairs. Separately count direct pin conflicts
and distinguish missing width coverage, resource failures and unchecked online reachability.

Use the supplied identification with a rooted icosahedral graph and a leaf. Verify all 31
unordered edges independently, including the sole leaf edge S0 to S1. For each sign s=±1
and shift b modulo 5, send U_i to U_(s i+b) and V_i to V_(s i+b+(s−1)/2) modulo 5.
This preserves the two neighbors V_i,V_(i−1) of each U_i. Fix both poles and the leaf.
Permute 1,3,4 freely on the 11 free vertices while fixing color 2. The leaf itself keeps
color 1 and only sees the pole of color 2. Check all actions against raw adjacencies and
the complete solution set. Partition the joint-only failures under D5, under S3 alone
and under their product, taking the least sorted sequence of (numeric site, color) pairs
in each orbit. Record orbit sizes, representatives and membership. These are finite data
for one anchored graph and do not prove a general coloring or originality claim.
