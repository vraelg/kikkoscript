tags = #{:prod, :staging}
cfg = { :db/host "localhost", :db/port 5432, :env :prod }
nums = [1, #_ 999, 2, #_ (1 + 2), 3]
inc = #(% + 1)
(tags, cfg, map inc nums)
