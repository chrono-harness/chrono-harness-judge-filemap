# chrono-harness-judge-filemap 使用说明

[English](USAGE.md) · [产品说明](../README.zh-CN.md) · [工作指南](../CLAUDE.zh-CN.md)

组件的用途、开发仓库和示例见 [Chrono Harness 用户与开发者入口](https://github.com/chrono-harness/chrono-harness-main)。

根据登记图计算变更影响和必须运行的测试。

开发分支为 `dev`。日常 PR 合入开发分支，正式版从 `main` 发布。

首次检出运行 `mise trust` 和 `mise run harness-setup`。普通安装为每个已选组织命令解析最新公开正式版。安装器核对实际文件，将版本与平台摘要写入 `.chrono-harness/state/tool-selection/versions.toml`，再将登记命令链接到 `.chrono-harness/bin/`。Rust 与 Verus 保持 [mise 配方](../.config/mise/conf.d/chrono-harness.toml)中的版本配对。

若需单独指定版本，在[模板答案](template-answers.yml)中设置 `tool_versions` 并同步[安装请求](installer/request.json)。临时运行 `CHRONO_TOOL_CHANNEL=preview mise run harness-setup`，也可将 `preview` 换成 `stable` 或精确的 `v` 标签。选版在发布新收据前失败时，原选择仍可用。修正输入后再次运行普通安装即可恢复本仓选择。各分支、标签和 detached HEAD 遵循相同规则。

[CI 安装入口](ci/install.sh)使用[固定 Action 的输出](ci/fixed-components/action.yml)及登记配方。Dependabot 单独提交 Action 更新。核对 PR 实际使用的版本时请查当次运行的原始报告。

开始任务时运行 `mise run harness-setup` 刷新根指南，成功后重新阅读本仓的 `AGENTS.md` 或 `CLAUDE.md`。完整规则和本仓开发步骤见根 [CLAUDE.md](../CLAUDE.md)。

用 `mise exec -- chrono-pr pr-reminders` 查看本地提醒，再运行 `mise exec -- chrono-pr pr-status --pr NUMBER --head-sha SHA` 查询 GitHub。

## 安装与检查故障

安装失败时先核对平台、下载错误和固定版本校验值。规则刷新失败会保留已有指令，恢复连接后重新运行安装命令。检查失败时核对首个诊断和两端提交，修正登记或输入后从仓库根目录重新检查。GitHub 的 `check` 还要核对同一候选的原始单元结果。

## 本仓验证

产品位于 [`crates/judge-filemap`](../crates/judge-filemap)。原生测试位于 [`crates/judge-filemap-tests`](../crates/judge-filemap-tests)。在仓库根目录运行 `mise exec -- ./check.sh` 按 Git 变更选择本仓的图与键比较证明、独立边界预期和原生测试。GitHub 汇总读取固定候选的单元原件。

无参数时，`./check.sh` 先安装登记的检查工具，再用调用者的 `PATH` 运行 `chrono-harness check`。有参数时，`./check.sh` 把参数交给登记的 Host Bootstrap 种子，按原生检查配置执行。

## 切换模板语言

要切换项目语言，在干净的工作区运行以下命令选择英文或简体中文。将生成文件和答案一起提交。

```sh
uvx --from copier==9.19.1 copier update --vcs-ref :current: --answers-file .chrono-harness/template-answers.yml --skip-answered --ask language
```

## 本地工作树维护

在主检出运行 `mise run harness-setup` 会按[发行固定值](maintenance-worker.toml)安装或刷新本克隆每两小时一次的维护。CI 和关联检出跳过安装。`CHRONO_WORKTREE_TIMER=off mise run harness-setup` 只跳过本次安装。要停用已有服务，在主检出运行 `mise exec -- chrono-worktree host-maintenance-uninstall --host-root . --label-prefix chrono.worktree`。

升级后用 `mise exec -- chrono-worktree status --host-root .` 查看登记与保护原因。旧登记不会自动改写。核对目标检出的归属、尚未交接的工作和[清理策略](cleanup.json)后，在主检出逐项运行 `mise exec -- chrono-worktree migrate --host-root . --path "$path" --adopt-cleanup-policy`，其中 `path` 是已登记检出的绝对路径。若迁移被拒绝，保留现场并按回执处理。

原策略以创建后 23 小时和 24 小时分别判定复用与删除。现在两者都要求连续空闲 24 小时，首次观察、受管使用和最近写入均须满足窗口。只读访问需使用租约。仍在使用、身份未知、诊断未交接或保全失败的工作继续保留。维护不删除原分支。按回执 `source_preservation` 中的 `original_ref`、`index_ref` 和 `retained_ref` 在新目录[恢复并核对差异](https://github.com/chrono-harness/chrono-harness-example/blob/4f6083cd8f3e1ee8147cf6ff7ed9ef2041fd7d55/README.md#L50)。
