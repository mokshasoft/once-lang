{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE EmptyDataDecls #-}
{-# LANGUAGE ExistentialQuantification #-}
{-# LANGUAGE NoMonomorphismRestriction #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}

{-# OPTIONS_GHC -Wno-overlapping-patterns #-}

module MAlonzo.Code.Once.Target.GpOrder where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.List.Relation.Unary.All
import qualified MAlonzo.Code.Data.Nat.Base

-- Once.Target.GpOrder.GpOrder
d_GpOrder_8 a0 = ()
data T_GpOrder_8 = C_gp'45'order_24 [AgdaAny] AgdaAny [AgdaAny]
-- Once.Target.GpOrder.GpOrder.block
d_block_18 :: T_GpOrder_8 -> [AgdaAny]
d_block_18 v0
  = case coe v0 of
      C_gp'45'order_24 v1 v2 v3 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Target.GpOrder.GpOrder.kept₀
d_kept'8320'_20 :: T_GpOrder_8 -> AgdaAny
d_kept'8320'_20 v0
  = case coe v0 of
      C_gp'45'order_24 v1 v2 v3 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Target.GpOrder.GpOrder.kept
d_kept_22 :: T_GpOrder_8 -> [AgdaAny]
d_kept_22 v0
  = case coe v0 of
      C_gp'45'order_24 v1 v2 v3 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Target.GpOrder.pick
d_pick_28 :: () -> AgdaAny -> [AgdaAny] -> Integer -> AgdaAny
d_pick_28 ~v0 v1 v2 v3 = du_pick_28 v1 v2 v3
du_pick_28 :: AgdaAny -> [AgdaAny] -> Integer -> AgdaAny
du_pick_28 v0 v1 v2
  = case coe v1 of
      [] -> coe v0
      (:) v3 v4
        -> case coe v2 of
             0 -> coe v0
             _ -> let v5 = subInt (coe v2) (coe (1 :: Integer)) in
                  coe (coe du_pick_28 (coe v3) (coe v4) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Target.GpOrder.seek
d_seek_48 ::
  () -> [AgdaAny] -> AgdaAny -> [AgdaAny] -> Integer -> AgdaAny
d_seek_48 ~v0 v1 v2 v3 v4 = du_seek_48 v1 v2 v3 v4
du_seek_48 ::
  [AgdaAny] -> AgdaAny -> [AgdaAny] -> Integer -> AgdaAny
du_seek_48 v0 v1 v2 v3
  = case coe v0 of
      [] -> coe du_pick_28 (coe v1) (coe v2) (coe v3)
      (:) v4 v5
        -> case coe v3 of
             0 -> coe v4
             _ -> let v6 = subInt (coe v3) (coe (1 :: Integer)) in
                  coe (coe du_seek_48 (coe v5) (coe v1) (coe v2) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Target.GpOrder._._.block
d_block_84 :: T_GpOrder_8 -> [AgdaAny]
d_block_84 v0 = coe d_block_18 (coe v0)
-- Once.Target.GpOrder._._.kept
d_kept_86 :: T_GpOrder_8 -> [AgdaAny]
d_kept_86 v0 = coe d_kept_22 (coe v0)
-- Once.Target.GpOrder._._.kept₀
d_kept'8320'_88 :: T_GpOrder_8 -> AgdaAny
d_kept'8320'_88 v0 = coe d_kept'8320'_20 (coe v0)
-- Once.Target.GpOrder._.at
d_at_90 :: () -> T_GpOrder_8 -> Integer -> AgdaAny
d_at_90 ~v0 v1 = du_at_90 v1
du_at_90 :: T_GpOrder_8 -> Integer -> AgdaAny
du_at_90 v0
  = coe
      du_seek_48 (coe d_block_18 (coe v0)) (coe d_kept'8320'_20 (coe v0))
      (coe d_kept_22 (coe v0))
-- Once.Target.GpOrder._.size
d_size_92 :: () -> T_GpOrder_8 -> Integer
d_size_92 ~v0 v1 = du_size_92 v1
du_size_92 :: T_GpOrder_8 -> Integer
du_size_92 v0
  = coe
      addInt
      (coe
         addInt (coe (1 :: Integer))
         (coe
            MAlonzo.Code.Data.List.Base.du_length_268 (d_kept_22 (coe v0))))
      (coe
         MAlonzo.Code.Data.List.Base.du_length_268 (d_block_18 (coe v0)))
-- Once.Target.GpOrder._.sclob
d_sclob_94 :: () -> T_GpOrder_8 -> Integer
d_sclob_94 ~v0 v1 = du_sclob_94 v1
du_sclob_94 :: T_GpOrder_8 -> Integer
du_sclob_94 v0
  = coe
      MAlonzo.Code.Data.List.Base.du_length_268 (d_block_18 (coe v0))
-- Once.Target.GpOrder._.pick-all
d_pick'45'all_110 ::
  () ->
  (AgdaAny -> ()) ->
  AgdaAny ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer -> AgdaAny
d_pick'45'all_110 ~v0 ~v1 ~v2 v3 v4 v5 v6
  = du_pick'45'all_110 v3 v4 v5 v6
du_pick'45'all_110 ::
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer -> AgdaAny
du_pick'45'all_110 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50 -> coe v1
      MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v6 v7
        -> case coe v0 of
             (:) v8 v9
               -> case coe v3 of
                    0 -> coe v1
                    _ -> let v10 = subInt (coe v3) (coe (1 :: Integer)) in
                         coe (coe du_pick'45'all_110 (coe v9) (coe v6) (coe v7) (coe v10))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Target.GpOrder._.seek-all
d_seek'45'all_130 ::
  () ->
  (AgdaAny -> ()) ->
  [AgdaAny] ->
  AgdaAny ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  AgdaAny ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer -> AgdaAny
d_seek'45'all_130 ~v0 ~v1 v2 ~v3 v4 v5 v6 v7 v8
  = du_seek'45'all_130 v2 v4 v5 v6 v7 v8
du_seek'45'all_130 ::
  [AgdaAny] ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  AgdaAny ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer -> AgdaAny
du_seek'45'all_130 v0 v1 v2 v3 v4 v5
  = case coe v2 of
      MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50
        -> coe du_pick'45'all_110 (coe v1) (coe v3) (coe v4) (coe v5)
      MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v8 v9
        -> case coe v0 of
             (:) v10 v11
               -> case coe v5 of
                    0 -> coe v8
                    _ -> let v12 = subInt (coe v5) (coe (1 :: Integer)) in
                         coe
                           (coe
                              du_seek'45'all_130 (coe v11) (coe v1) (coe v9) (coe v3) (coe v4)
                              (coe v12))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Target.GpOrder._.seek-kept
d_seek'45'kept_156 ::
  () ->
  (AgdaAny -> ()) ->
  [AgdaAny] ->
  AgdaAny ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22 -> AgdaAny
d_seek'45'kept_156 ~v0 ~v1 v2 ~v3 v4 v5 v6 v7 v8
  = du_seek'45'kept_156 v2 v4 v5 v6 v7 v8
du_seek'45'kept_156 ::
  [AgdaAny] ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22 -> AgdaAny
du_seek'45'kept_156 v0 v1 v2 v3 v4 v5
  = case coe v0 of
      [] -> coe du_pick'45'all_110 (coe v1) (coe v2) (coe v3) (coe v4)
      (:) v6 v7
        -> let v8 = subInt (coe v4) (coe (1 :: Integer)) in
           coe
             (case coe v5 of
                MAlonzo.Code.Data.Nat.Base.C_s'8804's_34 v11
                  -> coe
                       du_seek'45'kept_156 (coe v7) (coe v1) (coe v2) (coe v3) (coe v8)
                       (coe v11)
                _ -> MAlonzo.RTE.mazUnreachableError)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Target.GpOrder.Kept
d_Kept_180 a0 a1 a2 = ()
data T_Kept_180
  = C_kept'45'by_196 AgdaAny
                     MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
-- Once.Target.GpOrder.Kept.has₀
d_has'8320'_192 :: T_Kept_180 -> AgdaAny
d_has'8320'_192 v0
  = case coe v0 of
      C_kept'45'by_196 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Target.GpOrder.Kept.has
d_has_194 ::
  T_Kept_180 -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_has_194 v0
  = case coe v0 of
      C_kept'45'by_196 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Target.GpOrder.kept-map
d_kept'45'map_208 ::
  () ->
  (AgdaAny -> ()) ->
  (AgdaAny -> ()) ->
  T_GpOrder_8 ->
  (AgdaAny -> AgdaAny -> AgdaAny) -> T_Kept_180 -> T_Kept_180
d_kept'45'map_208 ~v0 ~v1 ~v2 v3 v4 v5
  = du_kept'45'map_208 v3 v4 v5
du_kept'45'map_208 ::
  T_GpOrder_8 ->
  (AgdaAny -> AgdaAny -> AgdaAny) -> T_Kept_180 -> T_Kept_180
du_kept'45'map_208 v0 v1 v2
  = case coe v2 of
      C_kept'45'by_196 v3 v4
        -> coe
             C_kept'45'by_196 (coe v1 (d_kept'8320'_20 (coe v0)) v3)
             (coe
                MAlonzo.Code.Data.List.Relation.Unary.All.du_map_164 (coe v1)
                (coe d_kept_22 (coe v0)) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Target.GpOrder._._.block
d_block_228 :: T_GpOrder_8 -> [AgdaAny]
d_block_228 v0 = coe d_block_18 (coe v0)
-- Once.Target.GpOrder._._.kept
d_kept_230 :: T_GpOrder_8 -> [AgdaAny]
d_kept_230 v0 = coe d_kept_22 (coe v0)
-- Once.Target.GpOrder._._.kept₀
d_kept'8320'_232 :: T_GpOrder_8 -> AgdaAny
d_kept'8320'_232 v0 = coe d_kept'8320'_20 (coe v0)
-- Once.Target.GpOrder._.at-all
d_at'45'all_236 ::
  () ->
  (AgdaAny -> ()) ->
  T_GpOrder_8 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  T_Kept_180 -> Integer -> AgdaAny
d_at'45'all_236 ~v0 ~v1 v2 v3 v4 = du_at'45'all_236 v2 v3 v4
du_at'45'all_236 ::
  T_GpOrder_8 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  T_Kept_180 -> Integer -> AgdaAny
du_at'45'all_236 v0 v1 v2
  = case coe v2 of
      C_kept'45'by_196 v3 v4
        -> coe
             du_seek'45'all_130 (coe d_block_18 (coe v0))
             (coe d_kept_22 (coe v0)) (coe v1) (coe v3) (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Target.GpOrder._.kept-at
d_kept'45'at_246 ::
  () ->
  (AgdaAny -> ()) ->
  T_GpOrder_8 ->
  T_Kept_180 ->
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22 -> AgdaAny
d_kept'45'at_246 ~v0 ~v1 v2 v3 = du_kept'45'at_246 v2 v3
du_kept'45'at_246 ::
  T_GpOrder_8 ->
  T_Kept_180 ->
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22 -> AgdaAny
du_kept'45'at_246 v0 v1
  = case coe v1 of
      C_kept'45'by_196 v2 v3
        -> coe
             du_seek'45'kept_156 (coe d_block_18 (coe v0))
             (coe d_kept_22 (coe v0)) (coe v2) (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Target.GpOrder.cover-suc
d_cover'45'suc_266 ::
  () ->
  AgdaAny ->
  AgdaAny ->
  AgdaAny ->
  [AgdaAny] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cover'45'suc_266 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_cover'45'suc_266 v5
du_cover'45'suc_266 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cover'45'suc_266 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v1 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe addInt (coe (1 :: Integer)) (coe v1))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe MAlonzo.Code.Data.Nat.Base.C_s'8804's_34 v3) (coe v4))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Target.GpOrder.pick-cover
d_pick'45'cover_284 ::
  () ->
  AgdaAny ->
  [AgdaAny] -> Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_pick'45'cover_284 ~v0 ~v1 v2 v3 = du_pick'45'cover_284 v2 v3
du_pick'45'cover_284 ::
  [AgdaAny] -> Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_pick'45'cover_284 v0 v1
  = case coe v0 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe (0 :: Integer))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe
                   MAlonzo.Code.Data.Nat.Base.C_s'8804's_34
                   (coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26))
                erased)
      (:) v2 v3
        -> case coe v1 of
             0 -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe (0 :: Integer))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe
                          MAlonzo.Code.Data.Nat.Base.C_s'8804's_34
                          (coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26))
                       erased)
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe
                    (coe
                       du_cover'45'suc_266 (coe du_pick'45'cover_284 (coe v3) (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Target.GpOrder.seek-cover-suc
d_seek'45'cover'45'suc_318 ::
  () ->
  AgdaAny ->
  AgdaAny ->
  [AgdaAny] ->
  AgdaAny ->
  [AgdaAny] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_seek'45'cover'45'suc_318 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6
  = du_seek'45'cover'45'suc_318 v6
du_seek'45'cover'45'suc_318 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_seek'45'cover'45'suc_318 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v1 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe addInt (coe (1 :: Integer)) (coe v1))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe MAlonzo.Code.Data.Nat.Base.C_s'8804's_34 v3) (coe v4))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Target.GpOrder.seek-cover
d_seek'45'cover_338 ::
  () ->
  [AgdaAny] ->
  AgdaAny ->
  [AgdaAny] -> Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_seek'45'cover_338 ~v0 v1 ~v2 v3 v4
  = du_seek'45'cover_338 v1 v3 v4
du_seek'45'cover_338 ::
  [AgdaAny] ->
  [AgdaAny] -> Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_seek'45'cover_338 v0 v1 v2
  = case coe v0 of
      [] -> coe du_pick'45'cover_284 (coe v1) (coe v2)
      (:) v3 v4
        -> case coe v2 of
             0 -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe (0 :: Integer))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe
                          MAlonzo.Code.Data.Nat.Base.C_s'8804's_34
                          (coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26))
                       erased)
             _ -> let v5 = subInt (coe v2) (coe (1 :: Integer)) in
                  coe
                    (coe
                       du_seek'45'cover'45'suc_318
                       (coe du_seek'45'cover_338 (coe v4) (coe v1) (coe v5)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Target.GpOrder.cover
d_cover_372 ::
  () ->
  T_GpOrder_8 -> Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cover_372 ~v0 v1 v2 = du_cover_372 v1 v2
du_cover_372 ::
  T_GpOrder_8 -> Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cover_372 v0 v1
  = coe
      du_seek'45'cover_338 (coe d_block_18 (coe v0))
      (coe d_kept_22 (coe v0)) (coe v1)
