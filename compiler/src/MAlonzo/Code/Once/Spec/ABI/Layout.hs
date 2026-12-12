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

module MAlonzo.Code.Once.Spec.ABI.Layout where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Nat
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.Unit
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.List.Relation.Unary.All
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.Spec.Float.Dyadic
import qualified MAlonzo.Code.Once.Spec.Float.Encoding
import qualified MAlonzo.Code.Once.Spec.Float.Value
import qualified MAlonzo.Code.Once.Spec.Signature

-- Once.Spec.ABI.Layout.words
d_words_8 :: MAlonzo.Code.Once.Spec.Signature.T_BTy_6 -> Integer
d_words_8 v0
  = case coe v0 of
      MAlonzo.Code.Once.Spec.Signature.C_unit_8 -> coe (0 :: Integer)
      MAlonzo.Code.Once.Spec.Signature.C_void_10 -> coe (0 :: Integer)
      MAlonzo.Code.Once.Spec.Signature.C_int_12 -> coe (1 :: Integer)
      MAlonzo.Code.Once.Spec.Signature.C_float_14 -> coe (1 :: Integer)
      MAlonzo.Code.Once.Spec.Signature.C__'42'__16 v1 v2
        -> coe addInt (coe d_words_8 (coe v1)) (coe d_words_8 (coe v2))
      MAlonzo.Code.Once.Spec.Signature.C__'43'__18 v1 v2
        -> coe
             addInt (coe (1 :: Integer))
             (coe
                MAlonzo.Code.Data.Nat.Base.d__'8852'__208 (coe d_words_8 (coe v1))
                (coe d_words_8 (coe v2)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Spec.ABI.Layout.Cell
d_Cell_18 :: ()
d_Cell_18 = erased
-- Once.Spec.ABI.Layout.Form
d_Form_20 = ()
data T_Form_20 = C_constructor_30
-- Once.Spec.ABI.Layout.Form.float-word
d_float'45'word_26 ::
  T_Form_20 ->
  MAlonzo.Code.Once.Spec.Float.Value.T_FloatVal_24 -> Integer -> ()
d_float'45'word_26 = erased
-- Once.Spec.ABI.Layout.Form.pad-cell
d_pad'45'cell_28 :: T_Form_20 -> Maybe Integer -> ()
d_pad'45'cell_28 = erased
-- Once.Spec.ABI.Layout.Read
d_Read_32 ::
  MAlonzo.Code.Once.Spec.Float.Dyadic.T_FloatFormat_30 -> T_Form_20
d_Read_32 = erased
-- Once.Spec.ABI.Layout.Written
d_Written_34 ::
  MAlonzo.Code.Once.Spec.Float.Dyadic.T_FloatFormat_30 -> T_Form_20
d_Written_34 = erased
-- Once.Spec.ABI.Layout.Layout
d_Layout_56 a0 a1 a2 a3 = ()
data T_Layout_56
  = C_l'45'unit_60 | C_l'45'int_64 | C_l'45'float_70 AgdaAny |
    C_l'45'pair_84 [Maybe Integer] [Maybe Integer] T_Layout_56
                   T_Layout_56 |
    C_l'45'inl_96 [Maybe Integer] [Maybe Integer] T_Layout_56
                  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 |
    C_l'45'inr_108 [Maybe Integer] [Maybe Integer] T_Layout_56
                   MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
-- Once.Spec.ABI.Layout.after
d_after_114 ::
  () ->
  () ->
  (AgdaAny -> AgdaAny) ->
  Integer ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_after_114 ~v0 ~v1 v2 v3 v4 = du_after_114 v2 v3 v4
du_after_114 ::
  (AgdaAny -> AgdaAny) ->
  Integer ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_after_114 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0 v4)
                       (coe MAlonzo.Code.Data.List.Base.du_drop_542 (coe v1) (coe v5)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Spec.ABI.Layout.both
d_both_132 ::
  () ->
  () ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  ([Maybe Integer] ->
   Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_both_132 ~v0 ~v1 v2 v3 = du_both_132 v2 v3
du_both_132 ::
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  ([Maybe Integer] ->
   Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_both_132 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> coe
                    du_after_114
                    (coe
                       (\ v5 ->
                          coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) (coe v5)))
                    (coe (0 :: Integer)) (coe v1 v4)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Spec.ABI.Layout.readWords
d_readWords_146 ::
  MAlonzo.Code.Once.Spec.Float.Dyadic.T_FloatFormat_30 ->
  MAlonzo.Code.Once.Spec.Signature.T_BTy_6 ->
  [Maybe Integer] -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_readWords_146 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Once.Spec.Signature.C_unit_8
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) (coe v2))
      MAlonzo.Code.Once.Spec.Signature.C_void_10
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.Spec.Signature.C_int_12
        -> case coe v2 of
             [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             (:) v3 v4
               -> case coe v3 of
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                           (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v5) (coe v4))
                    MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v3
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Spec.Signature.C_float_14
        -> case coe v2 of
             [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             (:) v3 v4
               -> case coe v3 of
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                              (coe
                                 MAlonzo.Code.Once.Spec.Float.Encoding.d_decode_142 (coe v0)
                                 (coe v5))
                              (coe v4))
                    MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v3
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Spec.Signature.C__'42'__16 v3 v4
        -> coe
             du_both_132 (coe d_readWords_146 (coe v0) (coe v3) (coe v2))
             (coe d_readWords_146 (coe v0) (coe v4))
      MAlonzo.Code.Once.Spec.Signature.C__'43'__18 v3 v4
        -> case coe v2 of
             [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             (:) v5 v6
               -> case coe v5 of
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
                      -> case coe v7 of
                           0 -> coe
                                  du_after_114 (coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38)
                                  (coe
                                     MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22
                                     (MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                                        (coe d_words_8 (coe v3)) (coe d_words_8 (coe v4)))
                                     (d_words_8 (coe v3)))
                                  (coe d_readWords_146 (coe v0) (coe v3) (coe v6))
                           1 -> coe
                                  du_after_114 (coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42)
                                  (coe
                                     MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22
                                     (MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                                        (coe d_words_8 (coe v3)) (coe d_words_8 (coe v4)))
                                     (d_words_8 (coe v4)))
                                  (coe d_readWords_146 (coe v0) (coe v4) (coe v6))
                           _ -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                    MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v5
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
