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

module MAlonzo.Code.Once.CCC.Codegen.StackDepthTable where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Char
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.String
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Once.CCC.Codegen.AllocExpand
import qualified MAlonzo.Code.Once.CCC.Codegen.StackDepth
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.Spec.Name

-- Once.CCC.Codegen.StackDepthTable.Key
d_Key_8 :: ()
d_Key_8 = erased
-- Once.CCC.Codegen.StackDepthTable.enc-name
d_enc'45'name_10 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> [Integer]
d_enc'45'name_10 v0
  = case coe v0 of
      MAlonzo.Code.Once.Spec.Name.C_canonical_12 v1
        -> coe
             MAlonzo.Code.Data.List.Base.du_concatMap_246
             (coe du_enc'45'part_18) (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable._.enc-part
d_enc'45'part_18 ::
  [MAlonzo.Code.Agda.Builtin.String.T_String_6] ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 -> [Integer]
d_enc'45'part_18 ~v0 v1 = du_enc'45'part_18 v1
du_enc'45'part_18 ::
  MAlonzo.Code.Agda.Builtin.String.T_String_6 -> [Integer]
du_enc'45'part_18 v0
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Data.List.Base.du_length_268 (coe du_cs_26 (coe v0)))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe MAlonzo.Code.Agda.Builtin.Char.d_primCharToNat_28)
         (coe du_cs_26 (coe v0)))
-- Once.CCC.Codegen.StackDepthTable._._.cs
d_cs_26 ::
  [MAlonzo.Code.Agda.Builtin.String.T_String_6] ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6]
d_cs_26 ~v0 v1 = du_cs_26 v1
du_cs_26 ::
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6]
du_cs_26 v0
  = coe MAlonzo.Code.Agda.Builtin.String.d_primStringToList_12 v0
-- Once.CCC.Codegen.StackDepthTable.enc-label
d_enc'45'label_28 ::
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> [Integer]
d_enc'45'label_28 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Label.C_mkLabelId_20 v1 v2 v3
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe d_enc'45'name_10 (coe v1))
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe MAlonzo.Code.Data.List.Base.du_length_268 v2) (coe v2))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3)
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable.enc-entry
d_enc'45'entry_36 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> [Integer]
d_enc'45'entry_36 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe (1 :: Integer))
             (coe d_enc'45'label_28 (coe v1))
      MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe (0 :: Integer))
             (coe d_enc'45'name_10 (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable.Cmp
d_Cmp_42 = ()
data T_Cmp_42 = C_lt_44 | C_eq_46 | C_gt_48
-- Once.CCC.Codegen.StackDepthTable.cmp
d_cmp_50 :: [Integer] -> [Integer] -> T_Cmp_42
d_cmp_50 v0 v1
  = case coe v0 of
      []
        -> case coe v1 of
             [] -> coe C_eq_46
             (:) v2 v3 -> coe C_lt_44
             _ -> MAlonzo.RTE.mazUnreachableError
      (:) v2 v3
        -> case coe v1 of
             [] -> coe C_gt_48
             (:) v4 v5
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe ltInt (coe v2) (coe v4)) (coe C_lt_44)
                    (coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe ltInt (coe v4) (coe v2)) (coe C_gt_48)
                       (coe d_cmp_50 (coe v3) (coe v5)))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable.Map
d_Map_62 a0 = ()
data T_Map_62
  = C_tip_66 | C_bin_68 Integer T_Map_62 [Integer] AgdaAny T_Map_62
-- Once.CCC.Codegen.StackDepthTable._.height
d_height_76 :: T_Map_62 -> Integer
d_height_76 v0
  = case coe v0 of
      C_tip_66 -> coe (0 :: Integer)
      C_bin_68 v1 v2 v3 v4 v5 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable._.node
d_node_80 ::
  T_Map_62 -> [Integer] -> AgdaAny -> T_Map_62 -> T_Map_62
d_node_80 v0 v1 v2 v3
  = coe
      C_bin_68
      (coe
         addInt (coe (1 :: Integer))
         (coe
            MAlonzo.Code.Data.Nat.Base.d__'8852'__208
            (coe d_height_76 (coe v0)) (coe d_height_76 (coe v3))))
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.CCC.Codegen.StackDepthTable._.rotR
d_rotR_90 ::
  () -> T_Map_62 -> [Integer] -> AgdaAny -> T_Map_62 -> T_Map_62
d_rotR_90 ~v0 v1 v2 v3 v4 = du_rotR_90 v1 v2 v3 v4
du_rotR_90 ::
  T_Map_62 -> [Integer] -> AgdaAny -> T_Map_62 -> T_Map_62
du_rotR_90 v0 v1 v2 v3
  = case coe v0 of
      C_tip_66
        -> coe
             C_bin_68
             (coe
                addInt (coe (1 :: Integer))
                (coe
                   MAlonzo.Code.Data.Nat.Base.d__'8852'__208 (coe (0 :: Integer))
                   (coe d_height_76 (coe v3))))
             (coe v0) (coe v1) (coe v2) (coe v3)
      C_bin_68 v4 v5 v6 v7 v8
        -> coe
             C_bin_68
             (coe
                addInt (coe (1 :: Integer))
                (coe
                   MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                   (coe d_height_76 (coe v5))
                   (coe
                      addInt (coe (1 :: Integer))
                      (coe
                         MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                         (coe d_height_76 (coe v8)) (coe d_height_76 (coe v3))))))
             (coe v5) (coe v6) (coe v7)
             (coe
                C_bin_68
                (coe
                   addInt (coe (1 :: Integer))
                   (coe
                      MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                      (coe d_height_76 (coe v8)) (coe d_height_76 (coe v3))))
                (coe v8) (coe v1) (coe v2) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable._.rotL
d_rotL_112 ::
  () -> T_Map_62 -> [Integer] -> AgdaAny -> T_Map_62 -> T_Map_62
d_rotL_112 ~v0 v1 v2 v3 v4 = du_rotL_112 v1 v2 v3 v4
du_rotL_112 ::
  T_Map_62 -> [Integer] -> AgdaAny -> T_Map_62 -> T_Map_62
du_rotL_112 v0 v1 v2 v3
  = case coe v3 of
      C_tip_66
        -> coe
             C_bin_68
             (coe
                addInt (coe (1 :: Integer))
                (coe
                   MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                   (coe d_height_76 (coe v0)) (coe (0 :: Integer))))
             (coe v0) (coe v1) (coe v2) (coe v3)
      C_bin_68 v4 v5 v6 v7 v8
        -> coe
             C_bin_68
             (coe
                addInt (coe (1 :: Integer))
                (coe
                   MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                   (coe
                      addInt (coe (1 :: Integer))
                      (coe
                         MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                         (coe d_height_76 (coe v0)) (coe d_height_76 (coe v5))))
                   (coe d_height_76 (coe v8))))
             (coe
                C_bin_68
                (coe
                   addInt (coe (1 :: Integer))
                   (coe
                      MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                      (coe d_height_76 (coe v0)) (coe d_height_76 (coe v5))))
                (coe v0) (coe v1) (coe v2) (coe v5))
             (coe v6) (coe v7) (coe v8)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable._.fixL
d_fixL_134 ::
  () -> T_Map_62 -> [Integer] -> AgdaAny -> T_Map_62 -> T_Map_62
d_fixL_134 ~v0 v1 v2 v3 v4 = du_fixL_134 v1 v2 v3 v4
du_fixL_134 ::
  T_Map_62 -> [Integer] -> AgdaAny -> T_Map_62 -> T_Map_62
du_fixL_134 v0 v1 v2 v3
  = case coe v0 of
      C_tip_66
        -> coe
             C_bin_68
             (coe
                addInt (coe (1 :: Integer))
                (coe
                   MAlonzo.Code.Data.Nat.Base.d__'8852'__208 (coe (0 :: Integer))
                   (coe d_height_76 (coe v3))))
             (coe v0) (coe v1) (coe v2) (coe v3)
      C_bin_68 v4 v5 v6 v7 v8
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe ltInt (coe d_height_76 (coe v5)) (coe d_height_76 (coe v8)))
             (coe
                du_rotR_90 (coe du_rotL_112 (coe v5) (coe v6) (coe v7) (coe v8))
                (coe v1) (coe v2) (coe v3))
             (coe du_rotR_90 (coe v0) (coe v1) (coe v2) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable._.fixR
d_fixR_158 ::
  () -> T_Map_62 -> [Integer] -> AgdaAny -> T_Map_62 -> T_Map_62
d_fixR_158 ~v0 v1 v2 v3 v4 = du_fixR_158 v1 v2 v3 v4
du_fixR_158 ::
  T_Map_62 -> [Integer] -> AgdaAny -> T_Map_62 -> T_Map_62
du_fixR_158 v0 v1 v2 v3
  = case coe v3 of
      C_tip_66
        -> coe
             C_bin_68
             (coe
                addInt (coe (1 :: Integer))
                (coe
                   MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                   (coe d_height_76 (coe v0)) (coe (0 :: Integer))))
             (coe v0) (coe v1) (coe v2) (coe v3)
      C_bin_68 v4 v5 v6 v7 v8
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe ltInt (coe d_height_76 (coe v8)) (coe d_height_76 (coe v5)))
             (coe
                du_rotL_112 (coe v0) (coe v1) (coe v2)
                (coe du_rotR_90 (coe v5) (coe v6) (coe v7) (coe v8)))
             (coe du_rotL_112 (coe v0) (coe v1) (coe v2) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable._.balance
d_balance_182 ::
  () -> T_Map_62 -> [Integer] -> AgdaAny -> T_Map_62 -> T_Map_62
d_balance_182 ~v0 v1 v2 v3 v4 = du_balance_182 v1 v2 v3 v4
du_balance_182 ::
  T_Map_62 -> [Integer] -> AgdaAny -> T_Map_62 -> T_Map_62
du_balance_182 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         ltInt (coe addInt (coe (1 :: Integer)) (coe d_height_76 (coe v3)))
         (coe d_height_76 (coe v0)))
      (coe du_fixL_134 (coe v0) (coe v1) (coe v2) (coe v3))
      (coe
         MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
         (coe
            ltInt (coe addInt (coe (1 :: Integer)) (coe d_height_76 (coe v0)))
            (coe d_height_76 (coe v3)))
         (coe du_fixR_158 (coe v0) (coe v1) (coe v2) (coe v3))
         (coe
            C_bin_68
            (coe
               addInt (coe (1 :: Integer))
               (coe
                  MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                  (coe d_height_76 (coe v0)) (coe d_height_76 (coe v3))))
            (coe v0) (coe v1) (coe v2) (coe v3)))
-- Once.CCC.Codegen.StackDepthTable._.insert
d_insert_192 :: () -> [Integer] -> AgdaAny -> T_Map_62 -> T_Map_62
d_insert_192 ~v0 v1 v2 v3 = du_insert_192 v1 v2 v3
du_insert_192 :: [Integer] -> AgdaAny -> T_Map_62 -> T_Map_62
du_insert_192 v0 v1 v2
  = case coe v2 of
      C_tip_66
        -> coe
             C_bin_68
             (coe
                addInt (coe (1 :: Integer))
                (coe
                   MAlonzo.Code.Data.Nat.Base.d__'8852'__208 (coe (0 :: Integer))
                   (coe (0 :: Integer))))
             (coe v2) (coe v0) (coe v1) (coe v2)
      C_bin_68 v3 v4 v5 v6 v7
        -> coe
             du_go_216 (coe v0) (coe v1) (coe v3) (coe v4) (coe v5) (coe v6)
             (coe v7) (coe d_cmp_50 (coe v0) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable._._.go
d_go_216 ::
  () ->
  [Integer] ->
  AgdaAny ->
  Integer ->
  T_Map_62 ->
  [Integer] -> AgdaAny -> T_Map_62 -> T_Cmp_42 -> T_Map_62
d_go_216 ~v0 v1 v2 v3 v4 v5 v6 v7 v8
  = du_go_216 v1 v2 v3 v4 v5 v6 v7 v8
du_go_216 ::
  [Integer] ->
  AgdaAny ->
  Integer ->
  T_Map_62 ->
  [Integer] -> AgdaAny -> T_Map_62 -> T_Cmp_42 -> T_Map_62
du_go_216 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      C_lt_44
        -> coe
             du_balance_182 (coe du_insert_192 (coe v0) (coe v1) (coe v3))
             (coe v4) (coe v5) (coe v6)
      C_eq_46
        -> coe C_bin_68 (coe v2) (coe v3) (coe v0) (coe v1) (coe v6)
      C_gt_48
        -> coe
             du_balance_182 (coe v3) (coe v4) (coe v5)
             (coe du_insert_192 (coe v0) (coe v1) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable._.lookup
d_lookup_218 :: () -> T_Map_62 -> [Integer] -> Maybe AgdaAny
d_lookup_218 ~v0 v1 v2 = du_lookup_218 v1 v2
du_lookup_218 :: T_Map_62 -> [Integer] -> Maybe AgdaAny
du_lookup_218 v0 v1
  = case coe v0 of
      C_tip_66 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      C_bin_68 v2 v3 v4 v5 v6
        -> coe
             du_go_236 (coe v3) (coe v5) (coe v6) (coe v1)
             (coe d_cmp_50 (coe v1) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable._._.go
d_go_236 ::
  () ->
  Integer ->
  T_Map_62 ->
  [Integer] ->
  AgdaAny -> T_Map_62 -> [Integer] -> T_Cmp_42 -> Maybe AgdaAny
d_go_236 ~v0 ~v1 v2 ~v3 v4 v5 v6 v7 = du_go_236 v2 v4 v5 v6 v7
du_go_236 ::
  T_Map_62 ->
  AgdaAny -> T_Map_62 -> [Integer] -> T_Cmp_42 -> Maybe AgdaAny
du_go_236 v0 v1 v2 v3 v4
  = case coe v4 of
      C_lt_44 -> coe du_lookup_218 (coe v0) (coe v3)
      C_eq_46 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1)
      C_gt_48 -> coe du_lookup_218 (coe v2) (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable._.fromList
d_fromList_238 ::
  () -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> T_Map_62
d_fromList_238 ~v0 = du_fromList_238
du_fromList_238 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> T_Map_62
du_fromList_238
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe
         (\ v0 ->
            coe
              du_insert_192
              (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v0))
              (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v0))))
      (coe C_tip_66)
-- Once.CCC.Codegen.StackDepthTable.Row
d_Row_248 = ()
data T_Row_248 = C_row_262 Bool Integer Integer
-- Once.CCC.Codegen.StackDepthTable.Row.r-bnd
d_r'45'bnd_256 :: T_Row_248 -> Bool
d_r'45'bnd_256 v0
  = case coe v0 of
      C_row_262 v1 v2 v3 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable.Row.r-past
d_r'45'past_258 :: T_Row_248 -> Integer
d_r'45'past_258 v0
  = case coe v0 of
      C_row_262 v1 v2 v3 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable.Row.r-frame
d_r'45'frame_260 :: T_Row_248 -> Integer
d_r'45'frame_260 v0
  = case coe v0 of
      C_row_262 v1 v2 v3 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable.maybe
d_maybe_268 ::
  () ->
  () -> AgdaAny -> (AgdaAny -> AgdaAny) -> Maybe AgdaAny -> AgdaAny
d_maybe_268 ~v0 ~v1 v2 v3 v4 = du_maybe_268 v2 v3 v4
du_maybe_268 ::
  AgdaAny -> (AgdaAny -> AgdaAny) -> Maybe AgdaAny -> AgdaAny
du_maybe_268 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3 -> coe v1 v3
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable.toDepths
d_toDepths_280 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  T_Map_62 ->
  Integer ->
  T_Map_62 ->
  Integer ->
  T_Map_62 -> MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Depths_366
d_toDepths_280 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_depths_404
      (coe
         (\ v6 ->
            coe
              du_maybe_268 (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
              (coe (\ v7 -> d_r'45'bnd_256 (coe v7)))
              (coe du_lookup_218 (coe v1) (coe d_enc'45'entry_36 (coe v6)))))
      (coe
         (\ v6 ->
            coe
              du_maybe_268 (coe (0 :: Integer))
              (coe
                 (\ v7 ->
                    addInt
                      (coe d_r'45'frame_260 (coe v7)) (coe d_r'45'past_258 (coe v7))))
              (coe du_lookup_218 (coe v1) (coe d_enc'45'entry_36 (coe v6)))))
      (coe
         (\ v6 ->
            coe
              du_maybe_268 (coe (0 :: Integer))
              (coe (\ v7 -> d_r'45'past_258 (coe v7)))
              (coe du_lookup_218 (coe v1) (coe d_enc'45'entry_36 (coe v6)))))
      (coe v2) (coe du_marked_298 (coe v3)) (coe v4)
      (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
      (coe
         (\ v6 ->
            coe
              du_maybe_268
              (coe MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_o'45'start_120)
              (coe (\ v7 -> v7))
              (coe du_lookup_218 (coe v5) (coe d_enc'45'label_28 (coe v6)))))
      (coe v0)
-- Once.CCC.Codegen.StackDepthTable._.marked
d_marked_298 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  T_Map_62 ->
  Integer ->
  T_Map_62 ->
  Integer ->
  T_Map_62 ->
  T_Map_62 ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Owner_118 -> Bool
d_marked_298 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_marked_298 v6 v7
du_marked_298 ::
  T_Map_62 ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Owner_118 -> Bool
du_marked_298 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_o'45'start_120
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_o'45'entry_122 v2
        -> coe
             du_maybe_268 (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
             (coe (\ v3 -> v3))
             (coe du_lookup_218 (coe v0) (coe d_enc'45'entry_36 (coe v2)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable.Op
d_Op_320 = ()
data T_Op_320
  = C_op'45'call_322 [Integer]
                     MAlonzo.Code.Once.CCC.Label.T_EntryId_22 |
    C_op'45'clo_324 | C_op'45'sig_326 Integer
-- Once.CCC.Codegen.StackDepthTable.Seg
d_Seg_328 = ()
data T_Seg_328
  = C_seg_342 MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Owner_118
              Integer [T_Op_320]
-- Once.CCC.Codegen.StackDepthTable.Seg.sg-own
d_sg'45'own_336 ::
  T_Seg_328 -> MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Owner_118
d_sg'45'own_336 v0
  = case coe v0 of
      C_seg_342 v1 v2 v3 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable.Seg.sg-frame
d_sg'45'frame_338 :: T_Seg_328 -> Integer
d_sg'45'frame_338 v0
  = case coe v0 of
      C_seg_342 v1 v2 v3 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable.Seg.sg-ops
d_sg'45'ops_340 :: T_Seg_328 -> [T_Op_320]
d_sg'45'ops_340 v0
  = case coe v0 of
      C_seg_342 v1 v2 v3 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable.op-of
d_op'45'of_344 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 ->
  Maybe T_Op_320
d_op'45'of_344 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'call_144 v3
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe C_op'45'call_322 (coe d_enc'45'entry_36 (coe v3)) (coe v3))
         MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'clo_146
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_op'45'clo_324)
         MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'sig_148 v3
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe
                   C_op'45'sig_326
                   (coe
                      MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_words'45'of_56 (coe v0)
                      (coe v3)))
         _ -> coe v2)
-- Once.CCC.Codegen.StackDepthTable.segments
d_segments_358 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532] ->
  [T_Seg_328]
d_segments_358 v0 v1
  = coe
      d_go_368 (coe v0) (coe v1) (coe v1)
      (coe MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_o'45'start_120)
      (coe (0 :: Integer))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
-- Once.CCC.Codegen.StackDepthTable._.go
d_go_368 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532] ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Owner_118 ->
  Integer -> [T_Op_320] -> [T_Seg_328] -> [T_Seg_328]
d_go_368 v0 v1 v2 v3 v4 v5 v6
  = case coe v2 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe C_seg_342 (coe v3) (coe v4) (coe v5)) (coe v6)
      (:) v7 v8
        -> coe
             d_at_400 (coe v0) (coe v1) (coe v7) (coe v8) (coe v3) (coe v4)
             (coe v5) (coe v6)
             (coe MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_kind_192 (coe v7))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable._._.o′
d_o'8242'_394 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532] ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Owner_118 ->
  Integer ->
  [T_Op_320] ->
  [T_Seg_328] -> MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Owner_118
d_o'8242'_394 ~v0 ~v1 v2 ~v3 v4 ~v5 ~v6 ~v7 = du_o'8242'_394 v2 v4
du_o'8242'_394 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532 ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Owner_118 ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Owner_118
du_o'8242'_394 v0 v1
  = coe
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_own_222 (coe v1)
      (coe v0)
-- Once.CCC.Codegen.StackDepthTable._._.more
d_more_396 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532] ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Owner_118 ->
  Integer ->
  [T_Op_320] -> [T_Seg_328] -> Maybe T_Op_320 -> [T_Op_320]
d_more_396 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 v8 = du_more_396 v6 v8
du_more_396 :: [T_Op_320] -> Maybe T_Op_320 -> [T_Op_320]
du_more_396 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2) (coe v0)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable._._.at
d_at_400 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532] ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Owner_118 ->
  Integer ->
  [T_Op_320] ->
  [T_Seg_328] ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 -> [T_Seg_328]
d_at_400 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = let v9
          = d_go_368
              (coe v0) (coe v1) (coe v3) (coe v4) (coe v5)
              (coe du_more_396 (coe v6) (coe d_op'45'of_344 (coe v0) (coe v8)))
              (coe v7) in
    coe
      (case coe v8 of
         MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'entry_150 v10 v11
           -> coe
                d_go_368 (coe v0) (coe v1) (coe v3)
                (coe du_o'8242'_394 (coe v2) (coe v4)) (coe v11)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe C_seg_342 (coe v4) (coe v5) (coe v6)) (coe v7))
         MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'label_152 v10
           -> coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   MAlonzo.Code.Once.CCC.Label.d__'8801''7495''7477'__58 (coe v10)
                   (coe
                      MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_skip'45'label_204))
                (coe
                   d_go_368 (coe v0) (coe v1) (coe v3)
                   (coe MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_o'45'start_120)
                   (coe (0 :: Integer))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe C_seg_342 (coe v4) (coe v5) (coe v6)) (coe v7)))
                (coe
                   d_go_368 (coe v0) (coe v1) (coe v3) (coe v4) (coe v5) (coe v6)
                   (coe v7))
         _ -> coe v9)
-- Once.CCC.Codegen.StackDepthTable.seg-map
d_seg'45'map_410 :: [T_Seg_328] -> T_Map_62
d_seg'45'map_410 v0
  = case coe v0 of
      [] -> coe C_tip_66
      (:) v1 v2
        -> case coe v1 of
             C_seg_342 v3 v4 v5
               -> case coe v3 of
                    MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_o'45'start_120
                      -> coe d_seg'45'map_410 (coe v2)
                    MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_o'45'entry_122 v6
                      -> coe
                           du_insert_192 (coe d_enc'45'entry_36 (coe v6)) (coe v1)
                           (coe d_seg'45'map_410 (coe v2))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable.mark
d_mark_428 ::
  Integer -> T_Map_62 -> [Integer] -> T_Map_62 -> T_Map_62
d_mark_428 v0 v1 v2 v3
  = case coe v0 of
      0 -> coe v3
      _ -> let v4 = subInt (coe v0) (coe (1 :: Integer)) in
           coe
             (coe
                d_by_458 (coe v4) (coe v1) (coe v2) (coe v3)
                (coe du_lookup_218 (coe v3) (coe v2)))
-- Once.CCC.Codegen.StackDepthTable.mark-ops
d_mark'45'ops_430 ::
  Integer -> T_Map_62 -> [T_Op_320] -> T_Map_62 -> T_Map_62
d_mark'45'ops_430 v0 v1 v2 v3
  = case coe v2 of
      [] -> coe v3
      (:) v4 v5
        -> case coe v4 of
             C_op'45'call_322 v6 v7
               -> coe
                    d_mark'45'ops_430 (coe v0) (coe v1) (coe v5)
                    (coe d_mark_428 (coe v0) (coe v1) (coe v6) (coe v3))
             C_op'45'clo_324
               -> coe d_mark'45'ops_430 (coe v0) (coe v1) (coe v5) (coe v3)
             C_op'45'sig_326 v6
               -> coe d_mark'45'ops_430 (coe v0) (coe v1) (coe v5) (coe v3)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable._.from
d_from_450 ::
  Integer ->
  T_Map_62 ->
  [Integer] -> T_Map_62 -> Maybe T_Seg_328 -> T_Map_62 -> T_Map_62
d_from_450 v0 v1 ~v2 ~v3 v4 v5 = du_from_450 v0 v1 v4 v5
du_from_450 ::
  Integer -> T_Map_62 -> Maybe T_Seg_328 -> T_Map_62 -> T_Map_62
du_from_450 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> case coe v4 of
             C_seg_342 v5 v6 v7
               -> coe d_mark'45'ops_430 (coe v0) (coe v1) (coe v7) (coe v3)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable._.by
d_by_458 ::
  Integer ->
  T_Map_62 -> [Integer] -> T_Map_62 -> Maybe Bool -> T_Map_62
d_by_458 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5 -> coe v3
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             du_from_450 (coe v0) (coe v1) (coe du_lookup_218 (coe v1) (coe v2))
             (coe
                du_insert_192 (coe v2)
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable.marks
d_marks_492 ::
  Integer -> T_Map_62 -> [T_Seg_328] -> T_Map_62 -> T_Map_62
d_marks_492 v0 v1 v2 v3
  = case coe v2 of
      [] -> coe v3
      (:) v4 v5
        -> case coe v4 of
             C_seg_342 v6 v7 v8
               -> let v9 = d_marks_492 (coe v0) (coe v1) (coe v5) (coe v3) in
                  coe
                    (case coe v6 of
                       MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_o'45'entry_122 v10
                         -> case coe v10 of
                              MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 v11
                                -> coe
                                     d_marks_492 (coe v0) (coe v1) (coe v5)
                                     (coe
                                        d_mark_428 (coe v0) (coe v1)
                                        (coe d_enc'45'entry_36 (coe v10)) (coe v3))
                              _ -> coe v9
                       _ -> coe v9)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable.d-max
d_d'45'max_518 :: Integer
d_d'45'max_518 = coe (4096 :: Integer)
-- Once.CCC.Codegen.StackDepthTable.DSt
d_DSt_520 = ()
data T_DSt_520 = C_d'45'busy_522 Bool | C_d'45'fin_524 T_Row_248
-- Once.CCC.Codegen.StackDepthTable.Ctx
d_Ctx_526 = ()
data T_Ctx_526 = C_ctx_540 T_Map_62 Integer T_Map_62
-- Once.CCC.Codegen.StackDepthTable.Ctx.c-cr
d_c'45'cr_534 :: T_Ctx_526 -> T_Map_62
d_c'45'cr_534 v0
  = case coe v0 of
      C_ctx_540 v1 v2 v3 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable.Ctx.c-cd
d_c'45'cd_536 :: T_Ctx_526 -> Integer
d_c'45'cd_536 v0
  = case coe v0 of
      C_ctx_540 v1 v2 v3 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable.Ctx.c-sm
d_c'45'sm_538 :: T_Ctx_526 -> T_Map_62
d_c'45'sm_538 v0
  = case coe v0 of
      C_ctx_540 v1 v2 v3 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable.clo-at
d_clo'45'at_542 :: T_Ctx_526 -> [Integer] -> Bool
d_clo'45'at_542 v0 v1
  = coe
      du_maybe_268 (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
      (coe (\ v2 -> v2))
      (coe du_lookup_218 (coe d_c'45'cr_534 (coe v0)) (coe v1))
-- Once.CCC.Codegen.StackDepthTable.depth
d_depth_550 ::
  Integer ->
  T_Ctx_526 ->
  [Integer] -> T_Map_62 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_depth_550 v0 v1 v2 v3
  = case coe v0 of
      0 -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18) (coe v3)
      _ -> let v4 = subInt (coe v0) (coe (1 :: Integer)) in
           coe
             (coe
                d_by_574 (coe v4) (coe v1) (coe v2) (coe v3)
                (coe du_lookup_218 (coe v3) (coe v2)))
-- Once.CCC.Codegen.StackDepthTable.depth-seg
d_depth'45'seg_552 ::
  Integer ->
  T_Ctx_526 ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  T_Seg_328 -> T_Map_62 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_depth'45'seg_552 v0 v1 v2 v3 v4 v5
  = case coe v4 of
      C_seg_342 v6 v7 v8
        -> coe
             du_fin_610 (coe v2) (coe v7)
             (coe
                d_depth'45'ops_554 (coe v0) (coe v1)
                (coe d_clo'45'at_542 (coe v1) (coe v2)) (coe v3) (coe v8) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable.depth-ops
d_depth'45'ops_554 ::
  Integer ->
  T_Ctx_526 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  [T_Op_320] -> T_Map_62 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_depth'45'ops_554 v0 v1 v2 v3 v4 v5
  = case coe v4 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe (0 :: Integer))
             (coe v5)
      (:) v6 v7
        -> coe
             du_one_676 (coe v0) (coe v1) (coe v2) (coe v3) (coe v7) (coe v5)
             (coe v6)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable._.by
d_by_574 ::
  Integer ->
  T_Ctx_526 ->
  [Integer] ->
  T_Map_62 ->
  Maybe T_DSt_520 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_by_574 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> case coe v5 of
             C_d'45'busy_522 v6
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                    (coe
                       du_insert_192 (coe v2)
                       (coe
                          C_d'45'busy_522 (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
                       (coe v3))
             C_d'45'fin_524 v6
               -> case coe v6 of
                    C_row_262 v7 v8 v9
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                           (coe
                              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v7)
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                 (coe addInt (coe v8) (coe v9)))
                              (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18))
                           (coe v3)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             d_from_586 (coe v0) (coe v1) (coe v2) (coe v3)
             (coe du_lookup_218 (coe d_c'45'sm_538 (coe v1)) (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable._._.from
d_from_586 ::
  Integer ->
  T_Ctx_526 ->
  [Integer] ->
  T_Map_62 ->
  Maybe T_Seg_328 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_from_586 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> case coe v5 of
             C_seg_342 v6 v7 v8
               -> case coe v6 of
                    MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_o'45'start_120
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                           (coe
                              MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe (0 :: Integer)))
                           (coe v3)
                    MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_o'45'entry_122 v9
                      -> coe
                           d_depth'45'seg_552 (coe v0) (coe v1) (coe v2) (coe v9) (coe v5)
                           (coe
                              du_insert_192 (coe v2)
                              (coe
                                 C_d'45'busy_522 (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8))
                              (coe v3))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe (0 :: Integer)))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable._.fin
d_fin_610 ::
  Integer ->
  T_Ctx_526 ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Owner_118 ->
  Integer ->
  [T_Op_320] ->
  T_Map_62 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_fin_610 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 ~v7 v8 = du_fin_610 v2 v5 v8
du_fin_610 ::
  [Integer] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_fin_610 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
        -> coe
             du_done_624 (coe v0) (coe v1) (coe v3) (coe v4)
             (coe du_lookup_218 (coe v4) (coe v0))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable._._.cut
d_cut_620 ::
  Integer ->
  T_Ctx_526 ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Owner_118 ->
  Integer ->
  [T_Op_320] ->
  T_Map_62 -> Integer -> T_Map_62 -> Maybe T_DSt_520 -> Bool
d_cut_620 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10
  = du_cut_620 v10
du_cut_620 :: Maybe T_DSt_520 -> Bool
du_cut_620 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
           -> case coe v2 of
                C_d'45'busy_522 v3 -> coe v3
                _ -> coe v1
         _ -> coe v1)
-- Once.CCC.Codegen.StackDepthTable._._.done
d_done_624 ::
  Integer ->
  T_Ctx_526 ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Owner_118 ->
  Integer ->
  [T_Op_320] ->
  T_Map_62 ->
  Integer ->
  T_Map_62 ->
  Maybe T_DSt_520 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_done_624 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 ~v7 v8 v9 v10
  = du_done_624 v2 v5 v8 v9 v10
du_done_624 ::
  [Integer] ->
  Integer ->
  Integer ->
  T_Map_62 ->
  Maybe T_DSt_520 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_done_624 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
            (coe
               MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_cut_620 (coe v4)))
            (coe
               MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
               (coe addInt (coe v1) (coe v2)) (coe d_d'45'max_518)))
         (coe
            MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
            (coe addInt (coe v1) (coe v2)))
         (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18))
      (coe
         du_insert_192 (coe v0)
         (coe
            C_d'45'fin_524
            (coe
               C_row_262
               (coe
                  MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                  (coe
                     MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_cut_620 (coe v4)))
                  (coe
                     MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                     (coe addInt (coe v1) (coe v2)) (coe d_d'45'max_518)))
               (coe v2) (coe v1)))
         (coe v3))
-- Once.CCC.Codegen.StackDepthTable._.rest
d_rest_658 ::
  Integer ->
  T_Ctx_526 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  T_Op_320 ->
  [T_Op_320] ->
  T_Map_62 ->
  Integer -> T_Map_62 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_rest_658 v0 v1 v2 v3 ~v4 v5 ~v6 v7 v8
  = du_rest_658 v0 v1 v2 v3 v5 v7 v8
du_rest_658 ::
  Integer ->
  T_Ctx_526 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  [T_Op_320] ->
  Integer -> T_Map_62 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_rest_658 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_add_668 (coe v5)
      (coe
         d_depth'45'ops_554 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
         (coe v6))
-- Once.CCC.Codegen.StackDepthTable._._.add
d_add_668 ::
  Integer ->
  T_Ctx_526 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  T_Op_320 ->
  [T_Op_320] ->
  T_Map_62 ->
  Integer ->
  T_Map_62 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_add_668 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10
  = du_add_668 v9 v10
du_add_668 ::
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_add_668 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Data.Nat.Base.d__'8852'__208 (coe v0) (coe v2))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable._.one
d_one_676 ::
  Integer ->
  T_Ctx_526 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  T_Op_320 ->
  [T_Op_320] ->
  T_Map_62 -> T_Op_320 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_one_676 v0 v1 v2 v3 ~v4 v5 v6 v7
  = du_one_676 v0 v1 v2 v3 v5 v6 v7
du_one_676 ::
  Integer ->
  T_Ctx_526 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  [T_Op_320] ->
  T_Map_62 -> T_Op_320 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_one_676 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      C_op'45'call_322 v7 v8
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.CCC.Label.d__'8801''7495''7473'__136 (coe v8)
                (coe v3))
             (coe
                du_rest_658 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe (0 :: Integer)) (coe v5))
             (coe
                du_call_688 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe d_depth_550 (coe v0) (coe v1) (coe v7) (coe v5)))
      C_op'45'clo_324
        -> coe
             du_rest_658 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v2)
                (coe (0 :: Integer))
                (coe addInt (coe (1 :: Integer)) (coe d_c'45'cd_536 (coe v1))))
             (coe v5)
      C_op'45'sig_326 v7
        -> coe
             du_rest_658 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v7)
             (coe v5)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable._._.call
d_call_688 ::
  Integer ->
  T_Ctx_526 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  T_Op_320 ->
  [T_Op_320] ->
  T_Map_62 ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_call_688 v0 v1 v2 v3 ~v4 v5 ~v6 ~v7 ~v8 v9
  = du_call_688 v0 v1 v2 v3 v5 v9
du_call_688 ::
  Integer ->
  T_Ctx_526 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  [T_Op_320] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_call_688 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
        -> case coe v6 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
               -> coe
                    du_rest_658 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                    (coe addInt (coe (1 :: Integer)) (coe v8)) (coe v7)
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
               -> coe
                    du_rest_658 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                    (coe (0 :: Integer)) (coe v7)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable.start-ops
d_start'45'ops_696 ::
  Integer ->
  T_Ctx_526 ->
  [T_Seg_328] -> T_Map_62 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_start'45'ops_696 v0 v1 v2 v3
  = case coe v2 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe (0 :: Integer))
             (coe v3)
      (:) v4 v5
        -> case coe v4 of
             C_seg_342 v6 v7 v8
               -> let v9
                        = d_start'45'ops_696 (coe v0) (coe v1) (coe v5) (coe v3) in
                  coe
                    (case coe v6 of
                       MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_o'45'start_120
                         -> coe
                              du_both_718 (coe v0) (coe v1) (coe v5)
                              (coe
                                 d_depth'45'ops_554 (coe v0) (coe v1)
                                 (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                                 (coe
                                    MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26
                                    (coe
                                       MAlonzo.Code.Once.Spec.Name.C_canonical_12
                                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                                 (coe v8) (coe v3))
                       _ -> coe v9)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable._.both
d_both_718 ::
  Integer ->
  T_Ctx_526 ->
  Integer ->
  [T_Op_320] ->
  [T_Seg_328] ->
  T_Map_62 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_both_718 v0 v1 ~v2 ~v3 v4 ~v5 v6 = du_both_718 v0 v1 v4 v6
du_both_718 ::
  Integer ->
  T_Ctx_526 ->
  [T_Seg_328] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_both_718 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
        -> coe
             du_more_728 (coe v4)
             (coe d_start'45'ops_696 (coe v0) (coe v1) (coe v2) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable._._.more
d_more_728 ::
  Integer ->
  T_Ctx_526 ->
  Integer ->
  [T_Op_320] ->
  [T_Seg_328] ->
  T_Map_62 ->
  Integer ->
  T_Map_62 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_more_728 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 v8 = du_more_728 v6 v8
du_more_728 ::
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_more_728 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Data.Nat.Base.d__'8852'__208 (coe v0) (coe v2))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable.all-entries
d_all'45'entries_742 ::
  Integer -> T_Ctx_526 -> Bool -> [T_Seg_328] -> T_Map_62 -> T_Map_62
d_all'45'entries_742 v0 v1 v2 v3 v4
  = case coe v3 of
      [] -> coe v4
      (:) v5 v6
        -> coe
             du_one_776 (coe v0) (coe v1) (coe v2) (coe v6) (coe v4)
             (coe d_sg'45'own_336 (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable._.visit
d_visit_768 ::
  Integer ->
  T_Ctx_526 ->
  Bool ->
  T_Seg_328 ->
  [T_Seg_328] ->
  T_Map_62 -> MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> T_Map_62
d_visit_768 v0 v1 v2 ~v3 v4 v5 v6 = du_visit_768 v0 v1 v2 v4 v5 v6
du_visit_768 ::
  Integer ->
  T_Ctx_526 ->
  Bool ->
  [T_Seg_328] ->
  T_Map_62 -> MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> T_Map_62
du_visit_768 v0 v1 v2 v3 v4 v5
  = coe
      d_all'45'entries_742 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe
            d_depth_550 (coe addInt (coe (1 :: Integer)) (coe v0)) (coe v1)
            (coe d_enc'45'entry_36 (coe v5)) (coe v4)))
-- Once.CCC.Codegen.StackDepthTable._.one
d_one_776 ::
  Integer ->
  T_Ctx_526 ->
  Bool ->
  T_Seg_328 ->
  [T_Seg_328] ->
  T_Map_62 ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Owner_118 -> T_Map_62
d_one_776 v0 v1 v2 ~v3 v4 v5 v6 = du_one_776 v0 v1 v2 v4 v5 v6
du_one_776 ::
  Integer ->
  T_Ctx_526 ->
  Bool ->
  [T_Seg_328] ->
  T_Map_62 ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Owner_118 -> T_Map_62
du_one_776 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_o'45'start_120
        -> coe
             d_all'45'entries_742 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_o'45'entry_122 v6
        -> case coe v6 of
             MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 v7
               -> coe
                    du_visit_768 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v6)
             MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 v7
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v2)
                    (coe
                       d_all'45'entries_742 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4))
                    (coe
                       du_visit_768 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable.clo-max
d_clo'45'max_782 :: [T_Seg_328] -> T_Map_62 -> Integer
d_clo'45'max_782 v0 v1
  = case coe v0 of
      [] -> coe (0 :: Integer)
      (:) v2 v3
        -> case coe v2 of
             C_seg_342 v4 v5 v6
               -> let v7 = d_clo'45'max_782 (coe v3) (coe v1) in
                  coe
                    (case coe v4 of
                       MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_o'45'entry_122 v8
                         -> case coe v8 of
                              MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 v9
                                -> coe
                                     MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                                     (coe
                                        du_at_796
                                        (coe
                                           du_lookup_218 (coe v1) (coe d_enc'45'entry_36 (coe v8))))
                                     (coe d_clo'45'max_782 (coe v3) (coe v1))
                              _ -> coe v7
                       _ -> coe v7)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable._.at
d_at_796 ::
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  [T_Op_320] -> [T_Seg_328] -> T_Map_62 -> Maybe T_DSt_520 -> Integer
d_at_796 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_at_796 v5
du_at_796 :: Maybe T_DSt_520 -> Integer
du_at_796 v0
  = let v1 = 0 :: Integer in
    coe
      (case coe v0 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
           -> case coe v2 of
                C_d'45'fin_524 v3
                  -> case coe v3 of
                       C_row_262 v4 v5 v6 -> coe addInt (coe v5) (coe v6)
                       _ -> MAlonzo.RTE.mazUnreachableError
                _ -> coe v1
         _ -> coe v1)
-- Once.CCC.Codegen.StackDepthTable.rows-of
d_rows'45'of_806 :: [T_Seg_328] -> T_Map_62 -> T_Map_62
d_rows'45'of_806 v0 v1
  = case coe v0 of
      [] -> coe C_tip_66
      (:) v2 v3
        -> case coe v2 of
             C_seg_342 v4 v5 v6
               -> case coe v4 of
                    MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_o'45'start_120
                      -> coe d_rows'45'of_806 (coe v3) (coe v1)
                    MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_o'45'entry_122 v7
                      -> coe
                           du_at_820 (coe v7) (coe v3) (coe v1)
                           (coe du_lookup_218 (coe v1) (coe d_enc'45'entry_36 (coe v7)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable._.at
d_at_820 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  [T_Op_320] ->
  [T_Seg_328] -> T_Map_62 -> Maybe T_DSt_520 -> T_Map_62
d_at_820 v0 ~v1 ~v2 v3 v4 v5 = du_at_820 v0 v3 v4 v5
du_at_820 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  [T_Seg_328] -> T_Map_62 -> Maybe T_DSt_520 -> T_Map_62
du_at_820 v0 v1 v2 v3
  = let v4 = d_rows'45'of_806 (coe v1) (coe v2) in
    coe
      (case coe v3 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
           -> case coe v5 of
                C_d'45'fin_524 v6
                  -> coe
                       du_insert_192 (coe d_enc'45'entry_36 (coe v0)) (coe v6)
                       (coe d_rows'45'of_806 (coe v1) (coe v2))
                _ -> coe v4
         _ -> coe v4)
-- Once.CCC.Codegen.StackDepthTable.labels
d_labels_828 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532] ->
  T_Map_62
d_labels_828 v0
  = coe
      du_go_836
      (coe MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_o'45'start_120)
      (coe v0) (coe C_tip_66)
-- Once.CCC.Codegen.StackDepthTable._.go
d_go_836 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532] ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Owner_118 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532] ->
  T_Map_62 -> T_Map_62
d_go_836 ~v0 v1 v2 v3 = du_go_836 v1 v2 v3
du_go_836 ::
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Owner_118 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532] ->
  T_Map_62 -> T_Map_62
du_go_836 v0 v1 v2
  = case coe v1 of
      [] -> coe v2
      (:) v3 v4
        -> coe
             du_go_836
             (coe
                MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_own_222 (coe v0)
                (coe v3))
             (coe v4)
             (coe
                du_add_854 (coe v0) (coe v3) (coe v2)
                (coe MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_kind_192 (coe v3)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepthTable._._.add
d_add_854 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532] ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Owner_118 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532] ->
  T_Map_62 ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 -> T_Map_62
d_add_854 ~v0 v1 v2 ~v3 v4 v5 = du_add_854 v1 v2 v4 v5
du_add_854 ::
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Owner_118 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532 ->
  T_Map_62 ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 -> T_Map_62
du_add_854 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'label_152 v4
        -> coe
             du_insert_192 (coe d_enc'45'label_28 (coe v4))
             (coe
                MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_own_222 (coe v0)
                (coe v1))
             (coe v2)
      _ -> coe v2
-- Once.CCC.Codegen.StackDepthTable.table
d_table_858 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532] ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Depths_366
d_table_858 v0 v1
  = coe
      d_finish_880 (coe v0) (coe v1)
      (coe
         d_all'45'entries_742 (coe d_fuel_872 (coe v0) (coe v1))
         (coe
            C_ctx_540 (coe d_cr_874 (coe v0) (coe v1))
            (coe d_cd_878 (coe v0) (coe v1)) (coe d_sm_870 (coe v0) (coe v1)))
         (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
         (coe d_ss_868 (coe v0) (coe v1))
         (coe d_m'8321'_876 (coe v0) (coe v1)))
-- Once.CCC.Codegen.StackDepthTable._.ss
d_ss_868 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532] ->
  [T_Seg_328]
d_ss_868 v0 v1 = coe d_segments_358 (coe v0) (coe v1)
-- Once.CCC.Codegen.StackDepthTable._.sm
d_sm_870 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532] ->
  T_Map_62
d_sm_870 v0 v1
  = coe d_seg'45'map_410 (coe d_ss_868 (coe v0) (coe v1))
-- Once.CCC.Codegen.StackDepthTable._.fuel
d_fuel_872 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532] ->
  Integer
d_fuel_872 v0 v1
  = coe
      addInt (coe (1 :: Integer))
      (coe
         MAlonzo.Code.Data.List.Base.du_length_268
         (d_ss_868 (coe v0) (coe v1)))
-- Once.CCC.Codegen.StackDepthTable._.cr
d_cr_874 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532] ->
  T_Map_62
d_cr_874 v0 v1
  = coe
      d_marks_492 (coe d_fuel_872 (coe v0) (coe v1))
      (coe d_sm_870 (coe v0) (coe v1)) (coe d_ss_868 (coe v0) (coe v1))
      (coe C_tip_66)
-- Once.CCC.Codegen.StackDepthTable._.m₁
d_m'8321'_876 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532] ->
  T_Map_62
d_m'8321'_876 v0 v1
  = coe
      d_all'45'entries_742 (coe d_fuel_872 (coe v0) (coe v1))
      (coe
         C_ctx_540 (coe d_cr_874 (coe v0) (coe v1)) (coe (0 :: Integer))
         (coe d_sm_870 (coe v0) (coe v1)))
      (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
      (coe d_ss_868 (coe v0) (coe v1)) (coe C_tip_66)
-- Once.CCC.Codegen.StackDepthTable._.cd
d_cd_878 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532] ->
  Integer
d_cd_878 v0 v1
  = coe
      d_clo'45'max_782 (coe d_ss_868 (coe v0) (coe v1))
      (coe d_m'8321'_876 (coe v0) (coe v1))
-- Once.CCC.Codegen.StackDepthTable._.finish
d_finish_880 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532] ->
  T_Map_62 -> MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Depths_366
d_finish_880 v0 v1 v2
  = coe
      du_from_888 (coe v0) (coe v1)
      (coe
         d_start'45'ops_696 (coe d_fuel_872 (coe v0) (coe v1))
         (coe
            C_ctx_540 (coe d_cr_874 (coe v0) (coe v1))
            (coe d_cd_878 (coe v0) (coe v1)) (coe d_sm_870 (coe v0) (coe v1)))
         (coe d_ss_868 (coe v0) (coe v1)) (coe v2))
-- Once.CCC.Codegen.StackDepthTable._._.from
d_from_888 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532] ->
  T_Map_62 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Depths_366
d_from_888 v0 v1 ~v2 v3 = du_from_888 v0 v1 v3
du_from_888 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Depths_366
du_from_888 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
        -> coe
             d_toDepths_280 (coe v0)
             (coe d_rows'45'of_806 (coe d_ss_868 (coe v0) (coe v1)) (coe v4))
             (coe v3) (coe d_cr_874 (coe v0) (coe v1))
             (coe d_clo'45'max_782 (coe d_ss_868 (coe v0) (coe v1)) (coe v4))
             (coe d_labels_828 (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
