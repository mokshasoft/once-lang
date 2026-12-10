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

module MAlonzo.Code.Once.Target.SymbolInjective where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Char
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.String
import qualified MAlonzo.Code.Data.Bool.ListAction
import qualified MAlonzo.Code.Data.Char.Properties
import qualified MAlonzo.Code.Data.Digit
import qualified MAlonzo.Code.Data.Empty
import qualified MAlonzo.Code.Data.Fin.Base
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.List.Properties
import qualified MAlonzo.Code.Data.List.Relation.Unary.All
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.Nat.DivMod
import qualified MAlonzo.Code.Data.Nat.Show
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Induction.WellFounded
import qualified MAlonzo.Code.Once.Name.Chars
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Target.Symbol
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core

-- Once.Target.SymbolInjective.decDigits
d_decDigits_6 :: [MAlonzo.Code.Agda.Builtin.Char.T_Char_6]
d_decDigits_6
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe '0')
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe '1')
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe '2')
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe '3')
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe '4')
                  (coe
                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe '5')
                     (coe
                        MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe '6')
                        (coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe '7')
                           (coe
                              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe '8')
                              (coe
                                 MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe '9')
                                 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))))))))
-- Once.Target.SymbolInjective.isDecDigit
d_isDecDigit_8 :: MAlonzo.Code.Agda.Builtin.Char.T_Char_6 -> Bool
d_isDecDigit_8 v0
  = coe
      MAlonzo.Code.Data.Bool.ListAction.du_any_14
      (coe
         (\ v1 ->
            eqInt
              (coe MAlonzo.Code.Once.Name.Chars.d_toNat_6 v0)
              (coe MAlonzo.Code.Once.Name.Chars.d_toNat_6 v1)))
      (coe d_decDigits_6)
-- Once.Target.SymbolInjective.IsDigitC
d_IsDigitC_14 :: MAlonzo.Code.Agda.Builtin.Char.T_Char_6 -> ()
d_IsDigitC_14 = erased
-- Once.Target.SymbolInjective.NotDigitC
d_NotDigitC_18 :: MAlonzo.Code.Agda.Builtin.Char.T_Char_6 -> ()
d_NotDigitC_18 = erased
-- Once.Target.SymbolInjective.among-elim
d_among'45'elim_30 ::
  (MAlonzo.Code.Agda.Builtin.Char.T_Char_6 -> ()) ->
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_among'45'elim_30 ~v0 v1 v2 v3 ~v4 = du_among'45'elim_30 v1 v2 v3
du_among'45'elim_30 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 -> AgdaAny
du_among'45'elim_30 v0 v1 v2
  = case coe v1 of
      (:) v3 v4
        -> case coe v2 of
             MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v7 v8
               -> coe
                    du_at_58 (coe v0) (coe v4) (coe v7) (coe v8)
                    (coe
                       eqInt (coe MAlonzo.Code.Once.Name.Chars.d_toNat_6 v0)
                       (coe MAlonzo.Code.Once.Name.Chars.d_toNat_6 v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Target.SymbolInjective._.at
d_at_58 ::
  (MAlonzo.Code.Agda.Builtin.Char.T_Char_6 -> ()) ->
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  AgdaAny ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_at_58 ~v0 v1 ~v2 v3 v4 v5 ~v6 v7 ~v8 ~v9
  = du_at_58 v1 v3 v4 v5 v7
du_at_58 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  AgdaAny ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Bool -> AgdaAny
du_at_58 v0 v1 v2 v3 v4
  = if coe v4
      then coe v2
      else coe du_among'45'elim_30 (coe v0) (coe v1) (coe v3)
-- Once.Target.SymbolInjective.digit-elim
d_digit'45'elim_68 ::
  (MAlonzo.Code.Agda.Builtin.Char.T_Char_6 -> ()) ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_digit'45'elim_68 ~v0 v1 v2 = du_digit'45'elim_68 v1 v2
du_digit'45'elim_68 ::
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
du_digit'45'elim_68 v0 v1 v2
  = coe du_among'45'elim_30 (coe v1) (coe d_decDigits_6) (coe v0)
-- Once.Target.SymbolInjective.alpha⇒¬digit
d_alpha'8658''172'digit_78 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_alpha'8658''172'digit_78 = erased
-- Once.Target.SymbolInjective._.f≢t
d_f'8802't_88 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_f'8802't_88 = erased
-- Once.Target.SymbolInjective._.at
d_at_92 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_at_92 = erased
-- Once.Target.SymbolInjective.showDigit10-isDigit
d_showDigit10'45'isDigit_102 ::
  MAlonzo.Code.Data.Fin.Base.T_Fin_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_showDigit10'45'isDigit_102 = erased
-- Once.Target.SymbolInjective.unescape-aux
d_unescape'45'aux_106 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6
d_unescape'45'aux_106 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v1 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v8 v9
        -> if coe v8
             then coe seq (coe v9) (coe 'z')
             else coe
                    seq (coe v9)
                    (case coe v2 of
                       MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v10 v11
                         -> if coe v10
                              then coe seq (coe v11) (coe '\'')
                              else coe
                                     seq (coe v11)
                                     (case coe v3 of
                                        MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v12 v13
                                          -> if coe v12
                                               then coe seq (coe v13) (coe '+')
                                               else coe
                                                      seq (coe v13)
                                                      (case coe v4 of
                                                         MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v14 v15
                                                           -> if coe v14
                                                                then coe seq (coe v15) (coe '*')
                                                                else coe
                                                                       seq (coe v15)
                                                                       (case coe v5 of
                                                                          MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v16 v17
                                                                            -> if coe v16
                                                                                 then coe
                                                                                        seq
                                                                                        (coe v17)
                                                                                        (coe '!')
                                                                                 else coe
                                                                                        seq
                                                                                        (coe v17)
                                                                                        (case coe
                                                                                                v6 of
                                                                                           MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v18 v19
                                                                                             -> if coe
                                                                                                     v18
                                                                                                  then coe
                                                                                                         seq
                                                                                                         (coe
                                                                                                            v19)
                                                                                                         (coe
                                                                                                            '?')
                                                                                                  else coe
                                                                                                         seq
                                                                                                         (coe
                                                                                                            v19)
                                                                                                         (case coe
                                                                                                                 v7 of
                                                                                                            MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v20 v21
                                                                                                              -> if coe
                                                                                                                      v20
                                                                                                                   then coe
                                                                                                                          seq
                                                                                                                          (coe
                                                                                                                             v21)
                                                                                                                          (coe
                                                                                                                             '.')
                                                                                                                   else coe
                                                                                                                          seq
                                                                                                                          (coe
                                                                                                                             v21)
                                                                                                                          (coe
                                                                                                                             v0)
                                                                                                            _ -> MAlonzo.RTE.mazUnreachableError)
                                                                                           _ -> MAlonzo.RTE.mazUnreachableError)
                                                                          _ -> MAlonzo.RTE.mazUnreachableError)
                                                         _ -> MAlonzo.RTE.mazUnreachableError)
                                        _ -> MAlonzo.RTE.mazUnreachableError)
                       _ -> MAlonzo.RTE.mazUnreachableError)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Target.SymbolInjective.unescape
d_unescape_124 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6
d_unescape_124 v0
  = coe
      d_unescape'45'aux_106 (coe v0)
      (coe
         MAlonzo.Code.Data.Char.Properties.d__'8799'__14 (coe v0) (coe 'z'))
      (coe
         MAlonzo.Code.Data.Char.Properties.d__'8799'__14 (coe v0) (coe 'q'))
      (coe
         MAlonzo.Code.Data.Char.Properties.d__'8799'__14 (coe v0) (coe 'p'))
      (coe
         MAlonzo.Code.Data.Char.Properties.d__'8799'__14 (coe v0) (coe 't'))
      (coe
         MAlonzo.Code.Data.Char.Properties.d__'8799'__14 (coe v0) (coe 'b'))
      (coe
         MAlonzo.Code.Data.Char.Properties.d__'8799'__14 (coe v0) (coe 'h'))
      (coe
         MAlonzo.Code.Data.Char.Properties.d__'8799'__14 (coe v0) (coe 'd'))
-- Once.Target.SymbolInjective.TagEsc
d_TagEsc_128 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] -> ()
d_TagEsc_128 = erased
-- Once.Target.SymbolInjective.GenEsc
d_GenEsc_136 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] -> ()
d_GenEsc_136 = erased
-- Once.Target.SymbolInjective.OrdChar
d_OrdChar_142 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] -> ()
d_OrdChar_142 = erased
-- Once.Target.SymbolInjective.ZClass
d_ZClass_148 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] -> ()
d_ZClass_148 = erased
-- Once.Target.SymbolInjective.toList-showNat′
d_toList'45'showNat'8242'_156 ::
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_toList'45'showNat'8242'_156 = erased
-- Once.Target.SymbolInjective.zec-class-aux
d_zec'45'class'45'aux_178 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Bool -> MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_zec'45'class'45'aux_178 ~v0 v1 v2 v3 v4 v5 v6 v7 v8
  = du_zec'45'class'45'aux_178 v1 v2 v3 v4 v5 v6 v7 v8
du_zec'45'class'45'aux_178 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Bool -> MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_zec'45'class'45'aux_178 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v0 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v8 v9
        -> if coe v8
             then coe
                    seq (coe v9)
                    (coe
                       MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe 'z')
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased))))
             else coe
                    seq (coe v9)
                    (case coe v1 of
                       MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v10 v11
                         -> if coe v10
                              then coe
                                     seq (coe v11)
                                     (coe
                                        MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                                        (coe
                                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe 'q')
                                           (coe
                                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                              (coe
                                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                                 erased))))
                              else coe
                                     seq (coe v11)
                                     (case coe v2 of
                                        MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v12 v13
                                          -> if coe v12
                                               then coe
                                                      seq (coe v13)
                                                      (coe
                                                         MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                                                         (coe
                                                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                            (coe 'p')
                                                            (coe
                                                               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                               erased
                                                               (coe
                                                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                  erased erased))))
                                               else coe
                                                      seq (coe v13)
                                                      (case coe v3 of
                                                         MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v14 v15
                                                           -> if coe v14
                                                                then coe
                                                                       seq (coe v15)
                                                                       (coe
                                                                          MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                                                                          (coe
                                                                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                             (coe 't')
                                                                             (coe
                                                                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                                erased
                                                                                (coe
                                                                                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                                   erased erased))))
                                                                else coe
                                                                       seq (coe v15)
                                                                       (case coe v4 of
                                                                          MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v16 v17
                                                                            -> if coe v16
                                                                                 then coe
                                                                                        seq
                                                                                        (coe v17)
                                                                                        (coe
                                                                                           MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                                                                                           (coe
                                                                                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                                              (coe
                                                                                                 'b')
                                                                                              (coe
                                                                                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                                                 erased
                                                                                                 (coe
                                                                                                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                                                    erased
                                                                                                    erased))))
                                                                                 else coe
                                                                                        seq
                                                                                        (coe v17)
                                                                                        (case coe
                                                                                                v5 of
                                                                                           MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v18 v19
                                                                                             -> if coe
                                                                                                     v18
                                                                                                  then coe
                                                                                                         seq
                                                                                                         (coe
                                                                                                            v19)
                                                                                                         (coe
                                                                                                            MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                                                                                                            (coe
                                                                                                               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                                                               (coe
                                                                                                                  'h')
                                                                                                               (coe
                                                                                                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                                                                  erased
                                                                                                                  (coe
                                                                                                                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                                                                     erased
                                                                                                                     erased))))
                                                                                                  else coe
                                                                                                         seq
                                                                                                         (coe
                                                                                                            v19)
                                                                                                         (case coe
                                                                                                                 v6 of
                                                                                                            MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v20 v21
                                                                                                              -> if coe
                                                                                                                      v20
                                                                                                                   then coe
                                                                                                                          seq
                                                                                                                          (coe
                                                                                                                             v21)
                                                                                                                          (coe
                                                                                                                             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                                                                                                                             (coe
                                                                                                                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                                                                                (coe
                                                                                                                                   'd')
                                                                                                                                (coe
                                                                                                                                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                                                                                   erased
                                                                                                                                   (coe
                                                                                                                                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                                                                                      erased
                                                                                                                                      erased))))
                                                                                                                   else coe
                                                                                                                          seq
                                                                                                                          (coe
                                                                                                                             v21)
                                                                                                                          (if coe
                                                                                                                                v7
                                                                                                                             then coe
                                                                                                                                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                                                                                                                                    (coe
                                                                                                                                       MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                                                                                                                                       (coe
                                                                                                                                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                                                                                          erased
                                                                                                                                          erased))
                                                                                                                             else coe
                                                                                                                                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                                                                                                                                    (coe
                                                                                                                                       MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                                                                                                                                       erased))
                                                                                                            _ -> MAlonzo.RTE.mazUnreachableError)
                                                                                           _ -> MAlonzo.RTE.mazUnreachableError)
                                                                          _ -> MAlonzo.RTE.mazUnreachableError)
                                                         _ -> MAlonzo.RTE.mazUnreachableError)
                                        _ -> MAlonzo.RTE.mazUnreachableError)
                       _ -> MAlonzo.RTE.mazUnreachableError)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Target.SymbolInjective.zec-class
d_zec'45'class_220 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_zec'45'class_220 v0
  = coe
      du_zec'45'class'45'aux_178
      (coe
         MAlonzo.Code.Data.Char.Properties.d__'8799'__14 (coe v0) (coe 'z'))
      (coe
         MAlonzo.Code.Data.Char.Properties.d__'8799'__14 (coe v0)
         (coe '\''))
      (coe
         MAlonzo.Code.Data.Char.Properties.d__'8799'__14 (coe v0) (coe '+'))
      (coe
         MAlonzo.Code.Data.Char.Properties.d__'8799'__14 (coe v0) (coe '*'))
      (coe
         MAlonzo.Code.Data.Char.Properties.d__'8799'__14 (coe v0) (coe '!'))
      (coe
         MAlonzo.Code.Data.Char.Properties.d__'8799'__14 (coe v0) (coe '?'))
      (coe
         MAlonzo.Code.Data.Char.Properties.d__'8799'__14 (coe v0) (coe '.'))
      (coe
         MAlonzo.Code.Once.Target.Symbol.d_symbol'45'char'63'_10 (coe v0))
-- Once.Target.SymbolInjective.zencL
d_zencL_224 ::
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6]
d_zencL_224
  = coe
      MAlonzo.Code.Data.List.Base.du_concatMap_246
      (coe MAlonzo.Code.Once.Target.Symbol.d_z'45'encode'45'char_36)
-- Once.Target.SymbolInjective.cons≢[]
d_cons'8802''91''93'_232 ::
  () ->
  AgdaAny ->
  [AgdaAny] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_cons'8802''91''93'_232 = erased
-- Once.Target.SymbolInjective.false≢true
d_false'8802'true_234 ::
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_false'8802'true_234 = erased
-- Once.Target.SymbolInjective.all-digits-mapped
d_all'45'digits'45'mapped_238 ::
  [MAlonzo.Code.Data.Fin.Base.T_Fin_10] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_all'45'digits'45'mapped_238 v0
  = case coe v0 of
      [] -> coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50
      (:) v1 v2
        -> coe
             MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 erased
             (d_all'45'digits'45'mapped_238 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Target.SymbolInjective.charsInBase-all-digits
d_charsInBase'45'all'45'digits_246 ::
  Integer -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_charsInBase'45'all'45'digits_246 v0
  = coe
      d_all'45'digits'45'mapped_238
      (coe
         MAlonzo.Code.Data.List.Base.du_foldl_230
         (coe
            (\ v1 v2 ->
               coe
                 MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2) (coe v1)))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
            (let v1 = 8 :: Integer in
             coe
               (let v2
                      = coe
                          MAlonzo.Code.Induction.WellFounded.du_wfRecBuilder_160
                          (coe
                             (\ v2 ->
                                let v3 = 8 :: Integer in
                                coe
                                  (\ v4 ->
                                     let v5
                                           = coe
                                               MAlonzo.Code.Data.Nat.Base.du__'47'__318 (coe v2)
                                               (coe (10 :: Integer)) in
                                     coe
                                       (let v6
                                              = coe
                                                  MAlonzo.Code.Data.Nat.DivMod.du__mod__1162
                                                  (coe v2) (coe (10 :: Integer)) in
                                        coe
                                          (case coe v5 of
                                             0 -> coe
                                                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                    (coe
                                                       MAlonzo.Code.Data.List.Base.du_'91'_'93'_270
                                                       (coe v6))
                                                    erased
                                             _ -> let v7 = subInt (coe v5) (coe (1 :: Integer)) in
                                                  coe
                                                    (coe
                                                       MAlonzo.Code.Data.Digit.du_cons_106 (coe v6)
                                                       (coe
                                                          v4 v5
                                                          (coe
                                                             MAlonzo.Code.Data.Digit.du_lem_144
                                                             (coe v7) (coe v3)
                                                             (coe
                                                                MAlonzo.Code.Data.Fin.Base.du_toℕ_18
                                                                (coe v6)))))))))) in
                coe
                  (let v3 = quotInt (coe v0) (coe (10 :: Integer)) in
                   coe
                     (let v4
                            = coe
                                MAlonzo.Code.Data.Nat.DivMod.du__mod__1162 (coe v0)
                                (coe (10 :: Integer)) in
                      coe
                        (case coe v3 of
                           0 -> coe
                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                  (coe MAlonzo.Code.Data.List.Base.du_'91'_'93'_270 (coe v4)) erased
                           _ -> let v5 = subInt (coe v3) (coe (1 :: Integer)) in
                                coe
                                  (coe
                                     MAlonzo.Code.Data.Digit.du_cons_106 (coe v4)
                                     (coe
                                        v2 v3
                                        (coe
                                           MAlonzo.Code.Data.Digit.du_lem_144 (coe v5) (coe v1)
                                           (coe
                                              MAlonzo.Code.Data.Fin.Base.du_toℕ_18
                                              (coe v4))))))))))))
-- Once.Target.SymbolInjective.∨-true-split
d_'8744''45'true'45'split_254 ::
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_'8744''45'true'45'split_254 v0 v1 ~v2
  = du_'8744''45'true'45'split_254 v0 v1
du_'8744''45'true'45'split_254 ::
  Bool -> Bool -> MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_'8744''45'true'45'split_254 v0 v1
  = if coe v0
      then coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 erased
      else coe
             seq (coe v1) (coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased)
-- Once.Target.SymbolInjective.identStart⇒¬digit
d_identStart'8658''172'digit_260 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_identStart'8658''172'digit_260 = erased
-- Once.Target.SymbolInjective._.go
d_go_270 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_270 = erased
-- Once.Target.SymbolInjective.HeadNotDigit
d_HeadNotDigit_276 ::
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] -> ()
d_HeadNotDigit_276 = erased
-- Once.Target.SymbolInjective.digit-prefix-unique
d_digit'45'prefix'45'unique_288 ::
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  AgdaAny ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_digit'45'prefix'45'unique_288 v0 v1 ~v2 ~v3 v4 v5 ~v6 ~v7 v8
  = du_digit'45'prefix'45'unique_288 v0 v1 v4 v5 v8
du_digit'45'prefix'45'unique_288 ::
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_digit'45'prefix'45'unique_288 v0 v1 v2 v3 v4
  = case coe v0 of
      []
        -> case coe v1 of
             []
               -> coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased (coe v4)
             (:) v5 v6
               -> coe
                    seq (coe v3) (coe MAlonzo.Code.Data.Empty.du_'8869''45'elim_12)
             _ -> MAlonzo.RTE.mazUnreachableError
      (:) v5 v6
        -> case coe v1 of
             []
               -> coe
                    seq (coe v2) (coe MAlonzo.Code.Data.Empty.du_'8869''45'elim_12)
             (:) v7 v8
               -> case coe v2 of
                    MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v11 v12
                      -> case coe v3 of
                           MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v15 v16
                             -> coe
                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                  (coe
                                     MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                     (coe
                                        du_digit'45'prefix'45'unique_288 (coe v6) (coe v8) (coe v12)
                                        (coe v16) erased))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Target.SymbolInjective.len-prefix-cancel
d_len'45'prefix'45'cancel_362 ::
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_len'45'prefix'45'cancel_362 v0 v1 ~v2 ~v3 ~v4 v5
  = du_len'45'prefix'45'cancel_362 v0 v1 v5
du_len'45'prefix'45'cancel_362 ::
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_len'45'prefix'45'cancel_362 v0 v1 v2
  = case coe v0 of
      []
        -> coe
             seq (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased (coe v2))
      (:) v3 v4
        -> case coe v1 of
             (:) v5 v6
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                       (coe du_len'45'prefix'45'cancel_362 (coe v4) (coe v6) erased))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Target.SymbolInjective._.cong-pred
d_cong'45'pred_394 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cong'45'pred_394 = erased
-- Once.Target.SymbolInjective.zenc++-nonempty
d_zenc'43''43''45'nonempty_408 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_zenc'43''43''45'nonempty_408 = erased
-- Once.Target.SymbolInjective.gen-split
d_gen'45'split_450 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_gen'45'split_450 ~v0 ~v1 ~v2 ~v3 ~v4 = du_gen'45'split_450
du_gen'45'split_450 :: MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_gen'45'split_450
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe MAlonzo.Code.Data.List.Properties.du_'8759''45'injective_48))
-- Once.Target.SymbolInjective.consStep
d_consStep_476 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_consStep_476 ~v0 ~v1 ~v2 ~v3 v4 v5 ~v6 = du_consStep_476 v4 v5
du_consStep_476 ::
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_consStep_476 v0 v1
  = case coe v0 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> case coe v4 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
                      -> coe
                           seq (coe v6)
                           (case coe v1 of
                              MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v7
                                -> case coe v7 of
                                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
                                       -> case coe v9 of
                                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
                                              -> coe
                                                   seq (coe v11)
                                                   (coe
                                                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                      erased
                                                      (coe
                                                         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                         (coe
                                                            MAlonzo.Code.Data.List.Properties.du_'8759''45'injective_48)))
                                            _ -> MAlonzo.RTE.mazUnreachableError
                                     _ -> MAlonzo.RTE.mazUnreachableError
                              MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v7
                                -> case coe v7 of
                                     MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v8
                                       -> coe MAlonzo.Code.Data.Empty.du_'8869''45'elim_12
                                     MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v8
                                       -> coe
                                            seq (coe v8)
                                            (coe MAlonzo.Code.Data.Empty.du_'8869''45'elim_12)
                                     _ -> MAlonzo.RTE.mazUnreachableError
                              _ -> MAlonzo.RTE.mazUnreachableError)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v2
        -> case coe v2 of
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v3
               -> case coe v1 of
                    MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v4
                      -> case coe v4 of
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
                             -> case coe v6 of
                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
                                    -> coe
                                         seq (coe v8)
                                         (coe MAlonzo.Code.Data.Empty.du_'8869''45'elim_12)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v4
                      -> case coe v4 of
                           MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v5
                             -> coe du_gen'45'split_450
                           MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v5
                             -> coe
                                  seq (coe v5) (coe MAlonzo.Code.Data.Empty.du_'8869''45'elim_12)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v3
               -> coe
                    seq (coe v3)
                    (case coe v1 of
                       MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v4
                         -> case coe v4 of
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
                                -> coe
                                     seq (coe v6) (coe MAlonzo.Code.Data.Empty.du_'8869''45'elim_12)
                              _ -> MAlonzo.RTE.mazUnreachableError
                       MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v4
                         -> case coe v4 of
                              MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v5
                                -> coe MAlonzo.Code.Data.Empty.du_'8869''45'elim_12
                              MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v5
                                -> coe
                                     seq (coe v5)
                                     (coe
                                        MAlonzo.Code.Data.List.Properties.du_'8759''45'injective_48)
                              _ -> MAlonzo.RTE.mazUnreachableError
                       _ -> MAlonzo.RTE.mazUnreachableError)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Target.SymbolInjective.zencL-inj
d_zencL'45'inj_690 ::
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_zencL'45'inj_690 = erased
-- Once.Target.SymbolInjective.ValidIdentChars
d_ValidIdentChars_720 ::
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] -> ()
d_ValidIdentChars_720 = erased
-- Once.Target.SymbolInjective.OpNameChars
d_OpNameChars_728 ::
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] -> ()
d_OpNameChars_728 = erased
-- Once.Target.SymbolInjective.NameChars
d_NameChars_736 :: [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] -> ()
d_NameChars_736 = erased
-- Once.Target.SymbolInjective.opName⇒¬digit
d_opName'8658''172'digit_742 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_opName'8658''172'digit_742 = erased
-- Once.Target.SymbolInjective.mangL
d_mangL_748 ::
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6]
d_mangL_748 v0
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe
         MAlonzo.Code.Data.Nat.Show.du_charsInBase_64 (coe (10 :: Integer))
         (coe
            MAlonzo.Code.Data.List.Base.du_length_268 (coe d_zencL_224 v0)))
      (coe d_zencL_224 v0)
-- Once.Target.SymbolInjective.Peel
d_Peel_752 :: [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] -> ()
d_Peel_752 = erased
-- Once.Target.SymbolInjective.zencL-vic
d_zencL'45'vic_762 ::
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_zencL'45'vic_762 v0 ~v1 = du_zencL'45'vic_762 v0
du_zencL'45'vic_762 ::
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_zencL'45'vic_762 v0
  = case coe v0 of
      (:) v1 v2
        -> coe
             du_go_784 (coe v1) (coe v2) (coe d_zec'45'class_220 (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Target.SymbolInjective._.head¬digit
d_head'172'digit_774 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_head'172'digit_774 = erased
-- Once.Target.SymbolInjective._.go
d_go_784 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_go_784 v0 v1 ~v2 v3 = du_go_784 v0 v1 v3
du_go_784 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_go_784 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v3
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    seq (coe v5)
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe 'z')
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                          (coe
                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4)
                             (coe d_zencL_224 v1))
                          (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v3
        -> case coe v3 of
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v4
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe 'z')
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe
                          MAlonzo.Code.Data.List.Base.du__'43''43'__32
                          (coe
                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe 'u')
                             (coe
                                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                (coe
                                   MAlonzo.Code.Data.Nat.Show.du_charsInBase_64
                                   (coe (10 :: Integer))
                                   (coe MAlonzo.Code.Agda.Builtin.Char.d_primCharToNat_28 v0))
                                (coe
                                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe '_')
                                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                          (coe d_zencL_224 v1))
                       (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased))
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v4
               -> coe
                    seq (coe v4)
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0)
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe d_zencL_224 v1)
                          (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased)))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Target.SymbolInjective.zencL-suffix-headND
d_zencL'45'suffix'45'headND_804 ::
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> AgdaAny
d_zencL'45'suffix'45'headND_804 ~v0 ~v1 v2
  = du_zencL'45'suffix'45'headND_804 v2
du_zencL'45'suffix'45'headND_804 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> AgdaAny
du_zencL'45'suffix'45'headND_804 v0
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v0)))
-- Once.Target.SymbolInjective.++-cons-≢[]
d_'43''43''45'cons'45''8802''91''93'_828 ::
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_'43''43''45'cons'45''8802''91''93'_828 = erased
-- Once.Target.SymbolInjective.mangL-nonempty
d_mangL'45'nonempty_836 ::
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_mangL'45'nonempty_836 = erased
-- Once.Target.SymbolInjective.joinUsL'
d_joinUsL''_852 ::
  [[MAlonzo.Code.Agda.Builtin.Char.T_Char_6]] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6]
d_joinUsL''_852 v0
  = case coe v0 of
      [] -> coe v0
      (:) v1 v2
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v1)
             (coe d_withSep_854 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Target.SymbolInjective.withSep
d_withSep_854 ::
  [[MAlonzo.Code.Agda.Builtin.Char.T_Char_6]] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6]
d_withSep_854 v0
  = case coe v0 of
      [] -> coe v0
      (:) v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe '_')
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v1)
                (coe d_withSep_854 (coe v2)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Target.SymbolInjective.peel
d_peel_872 ::
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_peel_872 v0 v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_peel_872 v0 v1
du_peel_872 ::
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_peel_872 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe
            du_len'45'prefix'45'cancel_362 (coe d_zencL_224 v0)
            (coe d_zencL_224 v1) erased))
-- Once.Target.SymbolInjective.withSep-inj
d_withSep'45'inj_904 ::
  [[MAlonzo.Code.Agda.Builtin.Char.T_Char_6]] ->
  [[MAlonzo.Code.Agda.Builtin.Char.T_Char_6]] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_withSep'45'inj_904 = erased
-- Once.Target.SymbolInjective.joinL-inj
d_joinL'45'inj_958 ::
  [[MAlonzo.Code.Agda.Builtin.Char.T_Char_6]] ->
  [[MAlonzo.Code.Agda.Builtin.Char.T_Char_6]] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_joinL'45'inj_958 = erased
-- Once.Target.SymbolInjective.ValidName
d_ValidName_1008 ::
  MAlonzo.Code.Agda.Builtin.String.T_String_6 -> ()
d_ValidName_1008 = erased
-- Once.Target.SymbolInjective.toList-showNat
d_toList'45'showNat_1014 ::
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_toList'45'showNat_1014 = erased
-- Once.Target.SymbolInjective.toList-zencode
d_toList'45'zencode_1020 ::
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_toList'45'zencode_1020 = erased
-- Once.Target.SymbolInjective.toList-mangle
d_toList'45'mangle_1026 ::
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_toList'45'mangle_1026 = erased
-- Once.Target.SymbolInjective._.L
d_L_1034 :: MAlonzo.Code.Agda.Builtin.String.T_String_6 -> Integer
d_L_1034 v0
  = coe
      MAlonzo.Code.Data.List.Base.du_length_268
      (coe
         MAlonzo.Code.Agda.Builtin.String.d_primStringToList_12
         (MAlonzo.Code.Once.Target.Symbol.d_z'45'encode_40 (coe v0)))
-- Once.Target.SymbolInjective.toList-joinUs
d_toList'45'joinUs_1038 ::
  [MAlonzo.Code.Agda.Builtin.String.T_String_6] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_toList'45'joinUs_1038 = erased
-- Once.Target.SymbolInjective.body-rel
d_body'45'rel_1058 ::
  [MAlonzo.Code.Agda.Builtin.String.T_String_6] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_body'45'rel_1058 = erased
-- Once.Target.SymbolInjective.PeelS
d_PeelS_1062 :: MAlonzo.Code.Agda.Builtin.String.T_String_6 -> ()
d_PeelS_1062 = erased
-- Once.Target.SymbolInjective.once-symbol-path-injective-peel
d_once'45'symbol'45'path'45'injective'45'peel_1070 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_once'45'symbol'45'path'45'injective'45'peel_1070 = erased
-- Once.Target.SymbolInjective._.M
d_M_1086 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_M_1086 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_M_1086 v5
du_M_1086 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_M_1086 v0
  = coe
      MAlonzo.Code.Once.Target.Symbol.d_join'45'us_48
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe MAlonzo.Code.Once.Target.Symbol.d_mangle'45'component_44)
         (coe MAlonzo.Code.Once.Spec.Name.d_parts_10 (coe v0)))
-- Once.Target.SymbolInjective._.teq
d_teq_1090 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_teq_1090 = erased
-- Once.Target.SymbolInjective._.bodyEq
d_bodyEq_1092 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_bodyEq_1092 = erased
-- Once.Target.SymbolInjective.once-symbol-path-injective
d_once'45'symbol'45'path'45'injective_1102 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_once'45'symbol'45'path'45'injective_1102 = erased
-- Once.Target.SymbolInjective.once-symbol-own-injective
d_once'45'symbol'45'own'45'injective_1124 ::
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_once'45'symbol'45'own'45'injective_1124 = erased
-- Once.Target.SymbolInjective.once-symbol-own-≢
d_once'45'symbol'45'own'45''8802'_1140 ::
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_once'45'symbol'45'own'45''8802'_1140 = erased
