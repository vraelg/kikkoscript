tags = #{:prod, :staging}
cfg = #:db{ :host "localhost", :port 5432, :_/env :prod }
nums = [1, #_ 999, 2, #_ (1 + 2), 3]
(tags, cfg, nums)
