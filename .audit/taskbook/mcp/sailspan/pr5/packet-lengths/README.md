# 发布程序的代表包长配置

使用 `scripts/release_matrix.py` 的 `prepare_matrix` 按发布索引生成可复现输入。将所选 `*.coverage.json` 放到解包目录根部，再运行 `sailspan coverage "$RELEASE_MATRIX/case_mark.coverage.json"`。路径相对于清单解析。改动 `samples` 可测试不同长度或包内容，`contract` 继续定义原域。

13 个配置所用源码、ELF、指令分支与长度选择的对应关系见 [源码研究](source-study.md)。每个结果可用 [矩阵](matrix.json) 找到对应的压缩报告。将 `case_mark` 的采样改为 `[{"length":0},{"length":81}]` 可以重现遗漏。八个 EXB2 配置的探索预算保留明确的循环覆盖义务，原始 0–8258 长度域仍参与每个查询。

矩阵的 `artifact` 记录生成时的 JSON 文件名。仓库中的压缩文件为 `reports/<name>.json.gz`，`sha256` 针对仓库中该压缩文件的字节。
